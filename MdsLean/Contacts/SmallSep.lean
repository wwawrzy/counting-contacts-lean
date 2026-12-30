/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Linkage

/-!
# A proper separation obtained from a disconnected deletion
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

universe l

variable {V W : Type l} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {A B D : Finset V}

/-- Two covering sides meeting precisely at D, with no cross edge. -/
structure Divide (G : SimpleGraph V) (A B D : Finset V) : Prop where
  cover : ∀ i, i ∈ A ∨ i ∈ B
  both : ∀ i, i ∈ A ∧ i ∈ B ↔ i ∈ D
  left : ∃ i, i ∈ A ∧ i ∉ B
  right : ∃ i, i ∈ B ∧ i ∉ A
  edges : ∀ i j, G.Adj i j → i ∈ A ∧ j ∈ A ∨ i ∈ B ∧ j ∈ B

namespace Divide

variable (P : Divide G A B D)
include P

omit [Fintype V] in
theorem swap : Divide G B A D :=
  ⟨fun i => (P.cover i).symm,fun i => and_comm.trans (P.both i),P.right,P.left,
    fun i j h => (P.edges i j h).symm⟩

theorem smaller : Fintype.card A < Fintype.card V := by
  obtain ⟨i,_,hi⟩ := P.right
  rw [Fintype.card_coe,← card_univ]
  exact card_lt_card ((ssubset_iff_of_subset (subset_univ A)).mpr ⟨i,mem_univ i,hi⟩)

omit [Fintype V] in
theorem larger : D.card < A.card := by
  obtain ⟨i,hi,hb⟩ := P.left
  have hs : D ⊆ A := fun j hj => ((P.both j).mpr hj).1
  exact card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨i,hi,fun h => hb ((P.both i).mpr h).2⟩)

theorem sizes : A.card + B.card = Fintype.card V + D.card := by
  have hu : A ∪ B = univ := eq_univ_of_forall (fun i => mem_union.mpr (P.cover i))
  have hd : A ∩ B = D := by ext i; rw [mem_inter,P.both i]
  rw [← card_union_add_card_inter,hu,hd,card_univ]

omit [Fintype V] in
theorem enlarge {x : V} (hx : x ∈ A) (hl : D.card + 1 < A.card) :
    Divide G A (insert x B) (insert x D) := by
  refine ⟨fun i => (P.cover i).imp_right (mem_insert_of_mem),?_,?_,?_,?_⟩
  · intro i
    by_cases h : i = x
    · subst i; simp [hx]
    · simp [h,P.both]
  · have hs : ¬ A ⊆ insert x D := by
      intro h
      have := card_le_card h
      have := card_insert_le x D
      omega
    obtain ⟨i,hi,hne⟩ := not_subset.mp hs
    refine ⟨i,hi,fun h => hne ?_⟩
    exact mem_insert.mpr ((mem_insert.mp h).imp_right fun hh => (P.both i).mp ⟨hi,hh⟩)
  · obtain ⟨i,hi,ha⟩ := P.right
    exact ⟨i,mem_insert_of_mem hi,ha⟩
  · intro i j h
    exact (P.edges i j h).imp_right fun hh => ⟨mem_insert_of_mem hh.1,mem_insert_of_mem hh.2⟩

end Divide

theorem divide_of_failure (h : ¬ Robust G k) :
    ∃ (A B D : Finset V), D.card < k ∧ Divide G A B D := by
  unfold Robust Linked at h
  push Not at h
  obtain ⟨D,hd,P,x,y,hx,hy,hpx,step,hpy⟩ := h
  let A := univ.filter fun i => i ∈ D ∨ P i
  let B := univ.filter fun i => i ∈ D ∨ ¬ P i
  have ha (i) : i ∈ A ↔ i ∈ D ∨ P i := by simp [A]
  have hb (i) : i ∈ B ↔ i ∈ D ∨ ¬ P i := by simp [B]
  change x ∉ D at hx
  change y ∉ D at hy
  refine ⟨A,B,D,hd,?_,?_,⟨x,?_,?_⟩,⟨y,?_,?_⟩,?_⟩
  · intro i; rw [ha,hb]; tauto
  · intro i; rw [ha,hb]; tauto
  · exact (ha _).mpr (.inr hpx)
  · simp [hb,hx,hpx]
  · exact (hb _).mpr (.inr hpy)
  · simp [ha,hy,hpy]
  · intro i j he
    rw [ha,ha,hb,hb]
    by_cases hi : i ∈ D
    · tauto
    by_cases hj : j ∈ D
    · tauto
    have hu := step i j hi hj he
    have hv := step j i hj hi he.symm
    tauto

end Wagner

end SimpleGraph.Contacts
