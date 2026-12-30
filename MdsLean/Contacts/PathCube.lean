/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Embedding
import MdsLean.Contacts.Triangle

/-!
# The third power of a path as a planar base (West–Will, Theorem 3.2)

Insert vertices in order in the triangular face formed by the last
three. The degree bound at i is the number of other indices at distance
at most three.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace West

variable {n : ℕ}

/-- Adjacency of indices at distance one, two or three. -/
def cube (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val ≤ j.val + 3 ∧ j.val ≤ i.val + 3
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem chain (hn : 3 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (A : Tile G) (f : ℕ → W),
      (∀ i < n, ∀ j < n, f i = f j → i = j) ∧
      (∀ i j, i < j → j < n → j ≤ i + 3 → G.Adj (f i) (f j)) ∧
      f (n - 3) = A.x ∧ f (n - 2) = A.y ∧ f (n - 1) = A.z := by
  induction n, hn using Nat.le_induction with
  | base =>
    let f : ℕ → Fin 3 := fun i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩
    let A : Tile (⊤ : SimpleGraph (Fin 3)) := ⟨triangle,0,1,by simp⟩
    have hi : ∀ i < 3, ∀ j < 3, f i = f j → i = j := by
      intro i hi j hj he
      simpa only [f,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val he
    refine ⟨Fin 3,inferInstance,⊤,A,f,hi,?_,rfl,rfl,?_⟩
    · intro i j h hj _
      exact fun he => h.ne (hi _ (by omega) _ hj he)
    · decide +revert
  | succ n hn ih =>
    obtain ⟨W, _, G, A, f, hi, he, hx, hy, hz⟩ := ih
    let g : ℕ → Option W := fun i => if i = n then none else some (f i)
    let B : Tile (fan G A.corners) := ⟨A.insertSphere,some A.y,some A.z,A.yz⟩
    have hb : B.z = none := A.new_side ⟨A.cy,A.fw_y.symm⟩
    refine ⟨Option W,inferInstance,_,B,g,?_,?_,?_,?_,?_⟩
    · intro i h1 j h2 h
      by_cases h3 : i = n <;> by_cases h4 : j = n <;> simp [g,h3,h4] at h
      · exact h3.trans h4.symm
      · exact hi _ (by omega) _ (by omega) h
    · intro i j hij hj hs
      have h1 : i ≠ n := by omega
      by_cases h2 : j = n
      · subst j
        simp only [g,if_neg h1,if_true,fan_right]
        have h : i = n - 3 ∨ i = n - 2 ∨ i = n - 1 := by omega
        rcases h with rfl|rfl|rfl
        · exact hx.symm ▸ A.cx
        · exact hy.symm ▸ A.cy
        · exact hz.symm ▸ A.cz
      · simp only [g,if_neg h1,if_neg h2]
        exact he i j hij (by omega) hs
    · rw [show n + 1 - 3 = n - 2 by omega]
      simp only [g,if_neg (by omega : n - 2 ≠ n),hy]
      rfl
    · rw [show n + 1 - 2 = n - 1 by omega]
      simp only [g,if_neg (by omega : n - 1 ≠ n),hz]
      rfl
    · rw [hb]
      simp [g]

theorem cube_plane (hn : 3 ≤ n) : Plane (cube n) := by
  obtain ⟨W, _, G, A, f, hi, he, _⟩ := chain hn
  refine A.S.plane.embed (f := fun i => f i.val) ?_ ?_
  · exact fun i j h => Fin.ext (hi i i.isLt j j.isLt h)
  · intro i j h
    change i ≠ j ∧ i.val ≤ j.val + 3 ∧ j.val ≤ i.val + 3 at h
    by_cases h1 : i.val < j.val
    · exact he _ _ h1 j.isLt h.2.2
    · exact (he _ _ (by omega : j.val < i.val) i.isLt h.2.1).symm

theorem base (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), cube n ≤ G ∧ Nonempty (Sphere G) :=
  cube_plane hn (by simpa)

theorem span {G : SimpleGraph (Fin n)} (h : cube n ≤ G) (i : Fin n) :
    min (n - 1) (i.val + 3) + 1 - (i.val - 3) ≤ (nbr G i).card + 1 := by
  have hs : Finset.Icc (i.val - 3) (min (n - 1) (i.val + 3)) ⊆
      (insert i (nbr G i)).image Fin.val := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    let t : Fin n := ⟨j,by omega⟩
    refine mem_image.mpr ⟨t,mem_insert.mpr ?_,rfl⟩
    by_cases he : t = i
    · exact .inl he
    · exact .inr (mem_nbr.mpr (h ⟨Ne.symm he, by change i.val ≤ j + 3; omega,
        by change j ≤ i.val + 3; omega⟩))
  have hh := (card_le_card hs).trans card_image_le
  rwa [Nat.card_Icc,card_insert_of_notMem (by simp)] at hh

end West

end SimpleGraph.Contacts
