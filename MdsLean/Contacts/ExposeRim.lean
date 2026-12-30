/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.OtherDiagonal
import MdsLean.Contacts.RimObstructions

/-!
# Choosing a triangulation that exposes the true rim
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

/-- Among all completions choose one maximising the degree of o. -/
theorem largest_star (h : Fill G) (o : V) :
    ∃ T : SimpleGraph V, G ≤ T ∧ Nonempty (Sphere T) ∧
      ∀ H : SimpleGraph V, G ≤ H → Sphere H → (nbr H o).card ≤ (nbr T o).card := by
  let A := (range (Fintype.card V+1)).filter fun n =>
    ∃ T : SimpleGraph V, G ≤ T ∧ Nonempty (Sphere T) ∧ (nbr T o).card = n
  have mem (T : SimpleGraph V) (ht : G ≤ T) (S : Sphere T) : (nbr T o).card ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),T,ht,⟨S⟩,rfl⟩
  obtain ⟨U,hu,⟨S⟩⟩ := h
  obtain ⟨n,hn,hm⟩ := exists_max_image A id ⟨_,mem U hu S⟩
  obtain ⟨T,ht,hs,rfl⟩ := (mem_filter.mp hn).2
  exact ⟨T,ht,hs,fun H hh R => hm _ (mem H hh R)⟩

theorem flip_increases (F : Flip T x y) : (nbr T F.a).card < (nbr F.graph F.a).card := by
  apply card_lt_card
  have hs : nbr T F.a ⊆ nbr F.graph F.a := by
    intro i hi
    exact mem_nbr.mpr (F.retained (mem_nbr.mp hi) (by simp [Flip.cut,F.xa.ne.symm,F.ya.ne.symm]))
  exact (ssubset_iff_of_subset hs).mpr ⟨F.b,mem_nbr.mpr F.added,fun h => F.fresh (mem_nbr.mp h)⟩

/-- Each edge between consecutive neighbours belongs to G. Otherwise
flipping it increases the degree of o while preserving all edges of G. -/
theorem expose (h : Plane G) (hg : Robust G 3) (hn : 4 ≤ Fintype.card V) (o : V) :
    ∃ (T : SimpleGraph V) (S : Sphere T), G ≤ T ∧ OriginalRim G S o := by
  obtain ⟨T,ht,⟨S⟩,hm⟩ := largest_star (h (by omega)) o
  refine ⟨T,S,ht,?_⟩
  intro i hi
  by_contra he
  let B : Bisect T i (S.next o i) := ⟨S,S.second hi,S.distinct hn (S.second hi)⟩
  let F : Flip T i (S.next o i) := ⟨S,B.edge,B.diff,diagonal_absent B ht hg he⟩
  have hh : G ≤ F.graph := fun _ _ e => F.retained (ht e) (avoids_cut he e)
  have hl := flip_increases F
  rw [show F.a = o from S.face hi] at hl
  exact (hm F.graph hh F.sphere).not_gt hl

theorem expand {e : V → W} {v₂ : W} (A : Opening G o U e v₂) (hu : U.IsPlanar) (hp : Plane G)
    (hg : Robust G 3) (hn : 4 ≤ Fintype.card V)
    (hx : 3 ≤ (nbr U (e o)).card) (hy : 3 ≤ (nbr U v₂).card) : Plane U := by
  obtain ⟨T,S,h,L⟩ := expose hp hg hn o
  exact A.reverse_contraction L hu h hx hy

end Wagner

end SimpleGraph.Contacts
