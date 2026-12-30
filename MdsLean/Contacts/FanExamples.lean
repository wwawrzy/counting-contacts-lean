/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts
import MdsLean.Contacts.ClosedClasses

/-!
# Planarity of the join of an independent pair and a path

In a triangle with base xy, insert successive vertices in the face bounded
by xy and the current end of the path. Deleting the base gives the example
used in Corollary 4.4.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- The current end lies opposite the fixed base of the active face. -/
theorem path_by_base (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (B : Tile G) (p : Fin (n + 1) → V),
      Function.Injective p ∧ p 0 = B.z ∧ (∀ i, G.Adj B.x (p i) ∧ G.Adj B.y (p i)) ∧
        ∀ i j, i.val + 1 = j.val → G.Adj (p i) (p j) := by
  induction n with
  | zero =>
    obtain ⟨V, _, G, B, _⟩ := stacked (n := 3) le_rfl
    refine ⟨V, inferInstance, G, B, fun _ => B.z, fun i j _ => Fin.ext (by omega),
      rfl, fun _ => ⟨B.xz, B.yz⟩, ?_⟩
    intro i j h
    omega
  | succ n ih =>
    obtain ⟨V, _, G, B, p, inj, start, both, path⟩ := ih
    let r : Fin (n + 2) → Option V := Fin.cases none fun i => some (p i)
    have rs (i : Fin (n + 1)) : r i.succ = some (p i) := by simp [r]
    have rz : r 0 = none := rfl
    refine ⟨Option V, inferInstance, _, B.child, r, ?_, rz.trans B.insert_third.symm, ?_, ?_⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [rs, rz] at h
      · rfl
      · contradiction
      · contradiction
      exact congrArg Fin.succ (inj (Option.some.inj h))
    · intro i
      cases i using Fin.cases with
      | zero => rw [rz]; exact ⟨B.cx, B.cy⟩
      | succ i => rw [rs]; exact both i
    intro i j h
    cases j using Fin.cases with
    | zero => simp at h
    | succ j =>
      rw [rs]
      cases i using Fin.cases with
      | zero =>
        have hj : j = 0 := Fin.ext (by simp at h; omega)
        rw [rz, hj, start]
        exact B.cz
      | succ i =>
        rw [rs]
        exact path i j (by simp at h; omega)

/-- The graph I₂ ∨ Pₙ is planar, also when the path is empty. -/
theorem fan_planar (n : ℕ) : (fanGraph 1 n).IsPlanar := by
  obtain ⟨V, _, G, B, p, inj, _, both, path⟩ := path_by_base n
  let a := fun i : Fin 2 => if i = 0 then B.x else B.y
  let b := fun i : Fin n => p i.castSucc
  have ab (i : Fin 2) (j : Fin n) : G.Adj (a i) (b j) := by
    unfold a b
    split
    · exact (both _).1
    exact (both _).2
  have inj' : Function.Injective (Sum.elim a b) := by
    rintro (i | i) (j | j) e
    · have h : a i = a j := e
      fin_cases i <;> fin_cases j <;> simp [a, B.edge.ne, B.edge.ne.symm] at h ⊢
    · exact ((ab i j).ne e).elim
    · exact ((ab j i).symm.ne e).elim
    exact congrArg Sum.inr (Fin.castSucc_injective _ (inj e))
  refine planar_minorClosed _ _ _ _ B.S.plane.isPlanar (minor_of_map inj' ?_)
  rintro (i | i) (j | j) hij
  · exact hij.elim
  · exact ab i j
  · exact (ab j i).symm
  rcases pathGraph_adj.mp (show (pathGraph n).Adj i j from hij) with e | e
  · exact path i.castSucc j.castSucc e
  exact (path j.castSucc i.castSucc e).symm

/-- Deleting independent vertices gives all the smaller examples. -/
theorem fan_planar_of_le {s : ℕ} (hs : s ≤ 1) (n : ℕ) : (fanGraph s n).IsPlanar := by
  refine planar_minorClosed _ _ _ _ (fan_planar n)
    (minor_of_map (φ := Sum.map (Fin.castLE (by omega)) id)
      (Sum.map_injective.mpr ⟨Fin.castLE_injective _, Function.injective_id⟩) ?_)
  rintro (i | i) (j | j) h
  · exact h.elim
  · trivial
  · trivial
  exact h

end SimpleGraph.Contacts
