/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Unused

/-!
# Counting unfilled faces at an individual vertex

For the construction of West and Will (Theorem 3.2), insert one new
vertex in every face of a base triangulation. Here an unfilled face
means one whose three corners are original vertices. Inserting into
such a face exchanges one open position for one extra neighbour at
each of its corners.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {X : Finset V} {i j : V}

namespace Sphere

variable (S : Sphere T)

/-- One outgoing dart per unfilled face incident to i. -/
def openAt (X : Finset V) (i : V) := (nbr T i).filter (fun j => (i,j) ∈ S.inside X)

theorem mem_open : j ∈ S.openAt X i ↔ T.Adj i j ∧ i ∈ X ∧ j ∈ X ∧ S.next i j ∈ X := by
  simp [openAt,S.mem_inside]

theorem open_sum (X : Finset V) : (S.inside X).card = ∑ i, (S.openAt X i).card := by
  have he : S.inside X = rows (S.openAt X) := by
    ext ⟨i,j⟩
    rw [mem_rows,S.mem_inside,S.mem_open]
  rw [he,card_rows]

theorem all_open (i : V) : S.openAt univ i = nbr T i := by ext; simp [S.mem_open]

end Sphere

namespace Tile

variable (A : Tile T)

theorem open_old (i : V) : A.insertSphere.openAt (X.image some) (some i) =
    (if i ∈ A.corners then (A.S.openAt X i).erase (A.fw i) else A.S.openAt X i).image some := by
  ext u
  cases u with
  | none => simp [Sphere.mem_open]
  | some j =>
    rw [Sphere.mem_open]
    change _ ∧ _ ∧ _ ∧ A.step (some i) (some j) ∈ _ ↔ _
    by_cases hi : i ∈ A.corners
    · by_cases hj : j = A.fw i
      · rw [A.new_side ⟨hi,hj⟩,if_pos hi]
        simp [hj]
      · rw [A.retained (fun h => hj h.2),if_pos hi]
        simp [hj,Sphere.mem_open]
    · rw [A.retained (fun h => hi h.1),if_neg hi]
      simp [Sphere.mem_open]

theorem open_new (X : Finset V) : A.insertSphere.openAt (X.image some) none = ∅ := by
  ext u
  simp [Sphere.mem_open]

theorem one_less (h : A.corners ⊆ X) (i : V) :
    (A.insertSphere.openAt (X.image some) (some i)).card + (if i ∈ A.corners then 1 else 0) =
      (A.S.openAt X i).card := by
  rw [A.open_old,card_image_of_injective _ (Option.some_injective V)]
  by_cases hi : i ∈ A.corners
  · rw [if_pos hi,if_pos hi]
    apply card_erase_add_one
    rw [A.S.mem_open,A.turn hi]
    exact ⟨A.fw_adj hi,h hi,h (A.forward hi),h (A.backward hi)⟩
  · rw [if_neg hi,if_neg hi,add_zero]

theorem open_total (h : A.corners ⊆ X) :
    (A.insertSphere.inside (X.image some)).card + 3 = (A.S.inside X).card := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => A.one_less h i)
  rw [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter,univ_inter,A.card] at he
  rw [Sphere.open_sum,Sphere.open_sum,Fintype.sum_option,A.open_new,card_empty,zero_add]
  exact he

theorem credit (h : A.corners ⊆ X) (i : V) :
    (nbr (fan T A.corners) (some i)).card +
      (A.insertSphere.openAt (X.image some) (some i)).card =
    (nbr T i).card + (A.S.openAt X i).card := by
  rw [fan_old_card,← A.one_less h]
  ac_rfl

end Tile

end SimpleGraph.Contacts
