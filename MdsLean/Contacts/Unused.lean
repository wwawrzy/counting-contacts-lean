/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Triangle

/-!
# Counting unused original faces

Count each original oriented triangle three times. After a face insertion
at most its three boundary darts disappear from the count. It follows that
there is always an available face until 2a−4 insertions have been made.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {X : Finset V} {i j : V}

/-- Darts belonging to faces whose three corners all lie in X. -/
def Sphere.inside (S : Sphere T) (X : Finset V) :=
  (rows (nbr T)).filter fun e => e.1 ∈ X ∧ e.2 ∈ X ∧ S.next e.1 e.2 ∈ X

theorem Sphere.mem_inside (S : Sphere T) :
    (i, j) ∈ S.inside X ↔ T.Adj i j ∧ i ∈ X ∧ j ∈ X ∧ S.next i j ∈ X := by
  simp [inside]

theorem Sphere.initial (S : Sphere T) :
    (S.inside univ).card + 12 = 6 * Fintype.card V := by
  have he : S.inside univ = rows (nbr T) := by ext ⟨i,j⟩; simp [inside]
  rw [he, card_rows]
  exact S.size

theorem Sphere.available (S : Sphere T) (h : 0 < (S.inside X).card) :
    ∃ A : Tile T, A.S = S ∧ A.corners ⊆ X := by
  obtain ⟨⟨i, j⟩, he⟩ := card_pos.mp h
  obtain ⟨hadj, hi, hj, hz⟩ := S.mem_inside.mp he
  refine ⟨⟨S,i,j,hadj⟩, rfl, ?_⟩
  exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hz))

namespace Tile

variable (A : Tile T)

theorem inside_left (X : Finset V) :
    (A.S.inside X).card ≤ (A.insertSphere.inside (X.image some)).card + 3 := by
  let D := A.corners.image fun i => (i, A.fw i)
  have hc : D.card ≤ 3 := A.card ▸ (card_image_le (s := A.corners) (f := fun i => (i, A.fw i)))
  have ht : (A.S.inside X \ D).card ≤ (A.insertSphere.inside (X.image some)).card := by
    refine card_le_card_of_injOn (fun e => (some e.1, some e.2)) ?_ ?_
    · rintro ⟨i,j⟩ h
      obtain ⟨hi, hn⟩ := mem_sdiff.mp h
      obtain ⟨he, hx, hy, hz⟩ := A.S.mem_inside.mp hi
      have hh : ¬ A.side i j := fun h =>
        hn (mem_image.mpr ⟨i, h.1, Prod.ext rfl h.2.symm⟩)
      apply A.insertSphere.mem_inside.mpr
      refine ⟨fan_some.mpr he, mem_image_of_mem _ hx, mem_image_of_mem _ hy, ?_⟩
      change A.step (some i) (some j) ∈ X.image some
      rw [A.retained hh]
      exact mem_image_of_mem _ hz
    · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ e
      simpa using e
  have := card_sdiff_add_card_inter (A.S.inside X) D
  have h' := card_le_card (inter_subset_right (s₁ := A.S.inside X) (s₂ := D))
  omega

theorem two_left (hx : A.x ∈ X) (hy : A.y ∈ X) : 2 ≤ (X ∩ A.corners).card := by
  have h : ({A.x, A.y} : Finset V) ⊆ X ∩ A.corners := by
    exact insert_subset (mem_inter.mpr ⟨hx, A.cx⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy, A.cy⟩))
  simpa only [card_pair A.edge.ne] using card_le_card h

theorem three_left (h : A.corners ⊆ X) : (X ∩ A.corners).card = 3 := by
  rw [inter_eq_right.mpr h, A.card]

end Tile

end SimpleGraph.Contacts
