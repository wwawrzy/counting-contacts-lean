/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Forest

/-!
# Lemma 2.1. Counting contacts with a spanning forest

In a triangulation T each forest edge is seen by its two endpoints and by
the distinct third vertices on its two faces. At x we may keep *all* forest
edges in the closed neighbourhood, including chords of the link. This only
strengthens the local bound. The hypotheses on an extension are separated
from the counting argument.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

lemma card_test (A : Finset V) (q : V → Prop) [DecidablePred q] :
    (A.filter q).card = ∑ x ∈ A, if q x then 1 else 0 := by simp

/-- Count a finite incidence relation first by rows and then by columns. -/
theorem incidence (A : Finset V) (B : Finset C) (p : V → C → Prop) [∀ x y, Decidable (p x y)] :
    (∑ x ∈ A, (B.filter (p x)).card) =
      ∑ y ∈ B, (A.filter fun x => p x y).card := by
  simp only [card_test]
  exact sum_comm

variable [Fintype V] {G T : SimpleGraph V} {f : V → C} {R : Finset V}

/-- Closed neighbourhood used in the component count. -/
def ball (T : SimpleGraph V) (x : V) : Finset V := insert x (nbr T x)

@[simp] lemma mem_ball {x y : V} : y ∈ ball T x ↔ y = x ∨ T.Adj x y := by
  simp [ball]

lemma card_ball (T : SimpleGraph V) (x : V) : (ball T x).card = (nbr T x).card + 1 := by
  exact card_insert_of_notMem (by simp)

theorem Forest.local_bound (F : Forest G f R) (h : G ≤ T) (x : V) :
    k G f x + (F.inside (ball T x)).card ≤ (nbr T x).card := by
  have he := F.labels_add_edges (ball T x)
  rw [card_ball, show ((ball T x).image f).card = _ from closed_labels T f x] at he
  have := k_mono h f x
  omega

/-- Each edge has two distinct common neighbours. -/
def TwoSides (T : SimpleGraph V) : Prop :=
  ∀ x y, T.Adj x y → 2 ≤ (nbr T x ∩ nbr T y).card

/-- Four distinct closed neighbourhoods see a given edge. -/
lemma TwoSides.four (h : TwoSides T) {x y : V} (he : T.Adj x y) :
    4 ≤ (univ.filter fun z => x ∈ ball T z ∧ y ∈ ball T z).card := by
  let S := nbr T x ∩ nbr T y
  have hx : x ∉ S := by simp [S]
  have hy : y ∉ insert x S := by simp [S, he.ne.symm]
  have sub : insert y (insert x S) ⊆
      univ.filter fun z => x ∈ ball T z ∧ y ∈ ball T z := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨mem_ball.mpr (.inr he.symm), mem_ball.mpr (.inl rfl)⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨mem_ball.mpr (.inl rfl), mem_ball.mpr (.inr he)⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    exact ⟨mem_ball.mpr (.inr (mem_nbr.mp h1).symm), mem_ball.mpr (.inr (mem_nbr.mp h2).symm)⟩
  apply le_trans _ (card_le_card sub)
  rw [card_insert_of_notMem hy, card_insert_of_notMem hx]
  exact Nat.add_le_add_right (Nat.add_le_add_right (h x y he) 1) 1

/-- The factor 4 in the global count includes both endpoints and both faces. -/
theorem Forest.four_count (F : Forest G f R) (h : G ≤ T) (hs : TwoSides T) :
    4 * (univ \ R).card ≤ ∑ x, (F.inside (ball T x)).card := by
  let p := fun x v => v ∈ ball T x ∧ F.up v ∈ ball T x
  have E (x : V) : F.inside (ball T x) = (univ \ R).filter (p x) := by
    ext v
    simp [p, and_left_comm]
  simp_rw [E]
  rw [incidence univ (univ \ R) p]
  have hl (v) (hv : v ∈ univ \ R) :
      4 ≤ (univ.filter fun x => p x v).card :=
    hs.four (h (F.step v (mem_sdiff.mp hv).2).1)
  simpa [mul_comm] using sum_le_sum hl

/-- The two properties of a triangulated supergraph used by Lemma 2.1.
No uniqueness of the embedding or choice of a particular outer face is needed. -/
structure Completion (G T : SimpleGraph V) : Prop where
  sub : G ≤ T
  sides : TwoSides T
  size : (∑ x, (nbr T x).card) + 12 ≤ 6 * Fintype.card V

/-- Lemma 2.1 for a graph with an explicitly supplied completion T. -/
theorem forest_bound [Fintype C] (P : Parts G f) (ht : Completion G T) :
    (∑ x, k G f x) + 12 ≤ 2 * Fintype.card V + 4 * Fintype.card C := by
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  have localSum := sum_le_sum (s := univ) (fun x _ => F.local_bound ht.sub x)
  rw [sum_add_distrib] at localSum
  have count := F.four_count ht.sub ht.sides
  have e := card_sdiff_add_card_eq_card (subset_univ R)
  rw [hr, card_univ] at e
  have := ht.size
  omega

end SimpleGraph.Contacts
