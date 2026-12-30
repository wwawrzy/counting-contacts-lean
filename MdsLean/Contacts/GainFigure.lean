/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.RingCode
import MdsLean.Contacts.SixEquality

/-!
# Adding the singleton y in Lemma 3.3

The four old corners form two connected parts. The vertex w on
the outside belongs to a third part. Adding the center y gives
one more contact to each corner and two contacts to y itself.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Gain

/-- The order is a, b, c, d, w, y. The last two vertices lie on
opposite sides of the four-cycle and are not adjacent. -/
def rings (i : Fin 6) : List (Fin 6) :=
  (#v[
    [1, 5, 3, 4],
    [2, 5, 0, 4],
    [3, 5, 1, 4],
    [0, 5, 2, 4],
    [0, 3, 2, 1],
    [0, 1, 2, 3]] : Vector (List (Fin 6)) 6).get i

theorem valid : RingCode.Valid rings := by decide +kernel

def color (i : Fin 6) : Fin 4 :=
  (#v[0, 0, 1, 1, 2, 3] : Vector (Fin 4) 6).get i

def X : Finset (Fin 6) := univ.erase 5

theorem in_X (i : Fin 6) : i ∈ X ↔ i ≠ 5 := by simp [X]

theorem outside : (5 : Fin 6) ∉ X := by simp [in_X]

theorem separate : Separate color X := by
  intro i hi
  rw [in_X, not_not] at hi
  subst i
  decide +kernel

theorem link {i j : Fin 6} (hi : i ∉ X) (e : valid.graph.Adj i j) : j ∈ X := by
  rw [in_X, not_not] at hi
  exact (in_X j).mpr (fun h => e.ne (hi.trans h.symm))

/-- The only two nonsingleton parts are the edges ab and cd. -/
theorem parts : Parts valid.graph color := by
  refine parts_of_propagate (by decide +kernel) fun p i j same hi step => ?_
  have edge : ∀ i j, color i = color j → i = j ∨ j ∈ rings i := by decide +kernel
  rcases edge i j same with rfl | e
  · exact hi
  · exact step i j same (valid.edge.mpr e) hi

/-- Before the insertion each of the five old vertices has two contacts. -/
theorem before (i : Fin 6) (hi : i ∈ X) : kept valid.graph color X i = 2 := by
  have edges : other valid.graph color X i =
      (univ.filter fun j => (j ≠ 5 ∧ j ∈ rings i) ∧ color j ≠ color i) := by
    ext j
    simp only [mem_other, in_X, valid.edge, mem_filter, mem_univ, true_and]
  have count : kept valid.graph color X i =
      ((univ.filter fun j => (j ≠ 5 ∧ j ∈ rings i) ∧ color j ≠ color i).image color).card := by
    unfold kept
    congr 1
    ext c
    simp only [edges, mem_image]
  rw [count]
  rw [in_X] at hi
  clear edges count
  revert i
  decide +kernel

theorem before_sum :
    (∑ x, k (valid.graph.induce (X : Set (Fin 6))) (labels color X) x) = 10 := by
  rw [kept_sum, sum_congr rfl before, sum_const, smul_eq_mul]
  decide +kernel

/-- The four new edges reach just two parts. -/
theorem at_y : (nbr valid.graph 5).card = 4 ∧ k valid.graph color 5 = 2 := by
  have seen : foreign valid.graph color 5 = {0, 1} := by
    ext c
    simp only [mem_foreign, valid.edge, mem_insert, mem_singleton]
    revert c
    decide +kernel
  rw [valid.degree, k, seen]
  decide +kernel

section Singleton

variable {V C : Type} [Fintype V] {A : Finset V} {y : V}

theorem put_back (mem : ∀ i, i ∈ A ↔ i ≠ y) : insert y A = univ := by
  ext i
  simp only [mem_insert, mem, mem_univ, iff_true]
  exact Classical.em _

theorem rest (mem : ∀ i, i ∈ A ↔ i ≠ y) : Aᶜ.card = 1 := by
  have eq : Aᶜ = {y} := by
    ext i
    rw [mem_compl, mem, not_not, mem_singleton]
  rw [eq, card_singleton]

theorem all_kept (G : SimpleGraph V) (f : V → C) (i : V) :
    kept G f univ i = k G f i := by
  have sep : Separate f univ := fun j hj => False.elim (hj (mem_univ j))
  have empty : withinSet G (univ : Finset V)ᶜ i = ∅ := by
    ext j
    simp [mem_within]
  rw [contacts_split sep, empty, card_empty, add_zero]

end Singleton

/-- Only the neighbors of y gain a contact. The fifth old vertex w
retains its two contacts. -/
theorem after (i : Fin 6) (hi : i ∈ X) :
    k valid.graph color i = if i = 4 then 2 else 3 := by
  have old := gain_at (H := valid.graph) separate outside hi
  rw [before i hi, put_back in_X, all_kept] at old
  rw [old]
  have e : valid.graph.Adj 5 i ↔ i ≠ 4 := by
    rw [valid.edge]
    rw [in_X] at hi
    exact (by decide +kernel : ∀ i : Fin 6, i ≠ 5 → (i ∈ rings 5 ↔ i ≠ 4)) i hi
  by_cases h : i = 4
  · rw [if_neg (mt e.mp (not_not.mpr h)), if_pos h]
  · rw [if_pos (e.mpr h), if_neg h]

/-- At each insertion the general estimate permits six more contacts.
This example attains the estimate, going from ten to sixteen. -/
theorem total : (∑ x, k valid.graph color x) = 16 := by
  have added := insert_singleton_contacts separate link outside
  rw [before_sum, at_y.1, at_y.2, put_back in_X, kept_sum] at added
  simp_rw [all_kept] at added
  exact added

theorem sharp : (nbr valid.graph 5).card + k valid.graph color 5 = 6 := by
  have le := six_increase valid.sphere parts separate (by decide +kernel) link
    (by rw [before_sum, rest in_X]; decide +kernel) outside
  have added := insert_singleton_contacts separate link outside
  rw [before_sum, put_back in_X, kept_sum] at added
  simp_rw [all_kept] at added
  rw [total] at added
  apply le_antisymm le
  omega

end Diagram.Gain

end SimpleGraph.Contacts
