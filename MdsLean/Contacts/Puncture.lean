/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Disk

/-!
# Removing the centre of a triangulated disk's exterior cone

The vertices adjacent to the centre become the boundary. Removing the
centre deletes precisely one incident edge at each boundary vertex.
These counts give the disk equation without further hypotheses.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Puncture

/-- All vertices other than the chosen centre o. -/
abbrev Rest (o : V) := {i : V // i ≠ o}

def graph (T : SimpleGraph V) (o : V) : SimpleGraph (Rest o) := T.induce {i | i ≠ o}

variable {T : SimpleGraph V} {o : V} {i j : Rest o}

theorem adj : (graph T o).Adj i j ↔ T.Adj i.val j.val := Iff.rfl

variable [Fintype V]

def rim (T : SimpleGraph V) (o : V) : Finset (Rest o) := univ.filter (fun i => T.Adj o i.val)

theorem mem : i ∈ rim T o ↔ T.Adj o i.val := by simp [rim]

theorem image_all (o : V) :
    (univ : Finset (Rest o)).image Subtype.val = univ.erase o := by
  ext i
  simp

theorem order (o : V) : Fintype.card (Rest o) + 1 = Fintype.card V := by
  rw [← card_univ, ← card_image_of_injective _ Subtype.val_injective, image_all,
    card_erase_add_one (mem_univ _),card_univ]

theorem image_rim (T : SimpleGraph V) (o : V) : (rim T o).image Subtype.val = nbr T o := by
  ext v
  rw [mem_image,mem_nbr]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact mem.mp hi
  · intro h
    exact ⟨⟨v,h.ne.symm⟩,mem.mpr h,rfl⟩

theorem length (T : SimpleGraph V) (o : V) : (rim T o).card = (nbr T o).card := by
  rw [← image_rim,card_image_of_injective _ Subtype.val_injective]

theorem neighbours (T : SimpleGraph V) (i : Rest o) :
    (nbr (graph T o) i).image Subtype.val = (nbr T i.val).erase o := by
  ext v
  rw [mem_image,mem_erase,mem_nbr]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.property,adj.mp (mem_nbr.mp hj)⟩
  · rintro ⟨h,he⟩
    exact ⟨⟨v,h⟩,mem_nbr.mpr he,rfl⟩

theorem degree (T : SimpleGraph V) (i : Rest o) :
    (nbr (graph T o) i).card + (if i ∈ rim T o then 1 else 0) = (nbr T i.val).card := by
  rw [← card_image_of_injective _ Subtype.val_injective,neighbours]
  split
  · next hi => exact card_erase_add_one (mem_nbr.mpr (mem.mp hi).symm)
  · next hi =>
      rw [erase_eq_of_notMem (fun h => hi (mem.mpr (mem_nbr.mp h).symm)),add_zero]

theorem size (S : Sphere T) (o : V) :
    (∑ i, (nbr (graph T o) i).card) + 2 * (rim T o).card + 6 = 6 * Fintype.card (Rest o) := by
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => degree T (o := o) i)
  rw [sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at hh
  have he := sum_erase_add univ (fun i => (nbr T i).card) (mem_univ o)
  rw [← image_all, sum_image Subtype.val_injective.injOn] at he
  dsimp only at he
  have h1 := S.size
  have h2 := order o
  have h3 := length T o
  rw [← hh,← h3] at he
  rw [← he,← h2] at h1
  omega

end Puncture

end SimpleGraph.Contacts
