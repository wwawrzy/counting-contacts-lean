/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Plane

/-!
# Adding one vertex with a prescribed neighbourhood

The type Option V keeps the old vertices in the image of some and names
the new one none. These counting and connectivity lemmas do not require
the new neighbours to lie on a particular face.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {G T : SimpleGraph V} {A B : Finset V} {i j : V}

/-- Adjoin a vertex adjacent precisely to A. -/
def fan (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj
    | some i, some j => G.Adj i j
    | some i, none => i ∈ A
    | none, some j => j ∈ A
    | none, none => False
  symm := by
    rintro (_ | i) (_ | j) h
    · exact h
    · exact h
    · exact h
    · exact (show G.Adj i j from h).symm
  loopless := by
    constructor
    rintro (_ | i)
    · exact id
    · exact fun h => G.irrefl h

@[simp] theorem fan_some : (fan T A).Adj (some i) (some j) ↔ T.Adj i j := Iff.rfl
@[simp] theorem fan_left : (fan T A).Adj none (some j) ↔ j ∈ A := Iff.rfl
@[simp] theorem fan_right : (fan T A).Adj (some i) none ↔ i ∈ A := Iff.rfl

theorem fan_mono (h : G ≤ T) (ha : A ⊆ B) : fan G A ≤ fan T B := by
  rintro (_ | i) (_ | j) he
  · exact he
  · exact ha he
  · exact ha he
  · exact h he

theorem fan_connected (h : T.Preconnected) (ha : A.Nonempty) :
    (fan T A).Preconnected := by
  obtain ⟨i, hi⟩ := ha
  let f : T →g fan T A := ⟨some, fun {_ _} he => he⟩
  have grow (v : Option V) : (fan T A).Reachable (some i) v := by
    cases v with
    | none => exact (fan_right.mpr hi).reachable
    | some j => exact (h i j).map f
  intro u v
  exact (grow u).symm.trans (grow v)

variable [Fintype V]

theorem fan_new (G : SimpleGraph V) (A : Finset V) :
    nbr (fan G A) none = A.image some := by
  ext v
  cases v <;> simp

theorem fan_old (G : SimpleGraph V) (A : Finset V) (i : V) :
    nbr (fan G A) (some i) =
      if i ∈ A then insert none ((nbr G i).image some) else (nbr G i).image some := by
  ext v
  split <;> cases v <;> simp_all

@[simp] theorem fan_new_card (G : SimpleGraph V) (A : Finset V) :
    (nbr (fan G A) none).card = A.card := by
  rw [fan_new, card_image_of_injective _ (Option.some_injective V)]

theorem fan_old_card (G : SimpleGraph V) (A : Finset V) (i : V) :
    (nbr (fan G A) (some i)).card = (nbr G i).card + if i ∈ A then 1 else 0 := by
  rw [fan_old]
  split <;> simp [card_insert_of_notMem, card_image_of_injective _ (Option.some_injective V)]

theorem fan_sum (G : SimpleGraph V) (A X : Finset V) :
    ∑ i ∈ X.image some, (nbr (fan G A) i).card =
      (∑ i ∈ X, (nbr G i).card) + (X ∩ A).card := by
  rw [sum_image (Option.some_injective V).injOn]
  simp_rw [fan_old_card]
  rw [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter]

theorem fan_size (G : SimpleGraph V) (A : Finset V) :
    ∑ i, (nbr (fan G A) i).card = (∑ i, (nbr G i).card) + 2 * A.card := by
  rw [Fintype.sum_option, fan_new_card]
  simp_rw [fan_old_card]
  rw [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
  omega

end SimpleGraph.Contacts
