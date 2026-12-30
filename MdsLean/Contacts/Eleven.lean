/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Faces

/-!
# Saving six edges at threshold eleven

A low internal degree d forces at least 11 − 2d consecutive pairs outside
X. Count the resulting faces at oriented edges of the complement. This gives
the extra six edges without a separate assumption about eleven contacts.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V}

namespace Sphere

variable (S : Sphere T)

/-- The ordered pairs at x whose two ends lie in B, indexed by the first end. -/
def corners (B : Finset V) (x : V) : Finset V :=
  (nbr T x).filter fun y => y ∈ B ∧ S.next x y ∈ B

/-- A face counted at its apex corresponds to the directed opposite edge. -/
theorem sum_corners (B : Finset V) :
    (∑ x, (S.corners B x).card) = arcs T B B := by
  have hh := S.rotate_sum (mark B B)
  rw [darts_mark] at hh
  simpa only [darts, mark, sum_boole, Nat.cast_id, corners] using hh

/-- Among neighbours in Y, at most d are followed by a neighbour in X. -/
theorem follow (X : Finset V) (x : V) :
    (withinSet T Xᶜ x).card ≤ (S.corners Xᶜ x).card + (withinSet T X x).card := by
  let A := (nbr T x).filter fun y => S.next x y ∈ X
  have ha : A.card = (withinSet T X x).card := by
    have e : withinSet T X x = (nbr T x).filter (· ∈ X) := by ext; simp [and_comm]
    rw [e]
    simpa only [sum_boole, Nat.cast_id, A] using
      S.ring_sum x (fun y => if y ∈ X then 1 else 0)
  rw [← ha]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hb, he⟩ := mem_within.mp hy
  by_cases h : S.next x y ∈ X
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_nbr.mpr he, h⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_nbr.mpr he, hb, mem_compl.mpr h⟩)

/-- c_x + d_x ≥ 6, including d_x ≥ 6. -/
theorem corners_add_deg (X : Finset V) (x : V) (h : 11 ≤ (nbr T x).card) :
    6 ≤ (S.corners Xᶜ x).card + (withinSet T X x).card := by
  have := S.follow X x
  have := within_compl T X x
  omega

include S in
/-- At least twelve directed edges, hence at least six edges, lie in Y. -/
theorem twelve_darts (X : Finset V) (h : ∀ x ∈ X, 11 ≤ (nbr T x).card)
    (hs : arcs T X X + 12 ≤ 6 * X.card) : 12 ≤ arcs T Xᶜ Xᶜ := by
  have hl := sum_le_sum (s := X) fun x hx => S.corners_add_deg X x (h x hx)
  rw [sum_const, smul_eq_mul, sum_add_distrib] at hl
  have hu := sum_le_sum_of_subset (f := fun x => (S.corners Xᶜ x).card) (subset_univ X)
  rw [S.sum_corners] at hu
  simp only at hu
  unfold arcs at hs
  omega

end Sphere

end SimpleGraph.Contacts
