/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Loss

/-!
# Lemma 3.5. The graph after simultaneous deletion

Keep X and the four vertices of degree three. Add the proved simple set of
diagonals, then restrict to the retained vertices. The degree calculation and
the number of remaining vertices do not assume that the result is planar.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {X : Finset V} {x y : V}

/-- Vertices left after removing all the quadrilateral centres. -/
def live (T : SimpleGraph V) (X : Finset V) : Finset V := (quads T X)ᶜ

theorem mem_live (h : x ∈ X) : x ∈ live T X :=
  mem_compl.mpr (fun hh => (mem_quads.mp hh).1 h)

theorem val_live {x : live T X} : x.val ∉ quads T X := mem_compl.mp x.property

/-- A graph with exactly four vertices of degree three, and all others of
degree six. The number of sixes is explicit. -/
def ThreeSix (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∃ A : Finset V, A.card = a ∧ Aᶜ.card = 4 ∧
    (∀ x ∈ A, (nbr G x).card = 6) ∧ (∀ y ∉ A, (nbr G y).card = 3)

namespace FourFaces

variable {f : V → C} (E : FourFaces T f X)

/-- The simultaneous removal and insertion. -/
def result : SimpleGraph (live T X) :=
  (T ⊔ E.diagonals).induce ((live T X : Finset V) : Set V)

/-- A start is compensated by a diagonal. Exactly the other corners cost a neighbor. -/
theorem result_deg (v : live T X) :
    (nbr E.result v).card + (E.losses v.val).card = (nbr T v.val).card := by
  let G := T ⊔ E.diagonals
  let x := v.val
  have h : (nbr E.result v).card = (withinSet G (live T X) x).card := by
    rw [← within_induce G (live T X) v, card_image_of_injective _ Subtype.val_injective]
    rfl
  have hu : withinSet G (live T X) x = withinSet T (live T X) x ∪ nbr E.diagonals x := by
    ext y
    rw [mem_within, mem_union, mem_within, mem_nbr]
    change _ ∧ (T.Adj x y ∨ E.diagonals.Adj x y) ↔ _
    exact ⟨fun h => h.2.imp_left (fun ht => ⟨h.1, ht⟩),
      fun h => h.elim (fun h => ⟨h.1, .inl h.2⟩)
        (fun hd => ⟨mem_live (E.diagonal_X hd).2, .inr hd⟩)⟩
  have hd : Disjoint (withinSet T (live T X) x) (nbr E.diagonals x) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu' hv
    exact SimpleGraph.disjoint_left.mp E.disjoint_diagonals x u (mem_within.mp hu').2 (mem_nbr.mp hv)
  rw [h, hu, card_union_of_disjoint hd, add_assoc, E.replaced]
  exact (add_comm _ _).trans (within_compl T (quads T X) x)

/-- If x has six neighbors outside its part, then x still has at least six neighbors. -/
theorem keeps_six (v : live T X)
    (h : 6 + (own T f X v.val).card ≤ (nbr T v.val).card) : 6 ≤ (nbr E.result v).card := by
  have := E.result_deg v
  have := E.lost_le v.val
  omega

/-- Two corners of each quadrilateral lose a neighbor. -/
theorem losses_sum : (∑ x ∈ live T X, (E.losses x).card) = 2 * (quads T X).card := by
  unfold losses
  rw [incidence]
  have two (y) (hy : y ∈ quads T X) :
      ((live T X).filter fun x => T.Adj x y ∧ ¬ E.Start x y).card = 2 := by
    have eq : ((live T X).filter fun x => T.Adj x y ∧ ¬ E.Start x y) =
        nbr T y \ E.S.equalPairs f y := by
      ext x
      rw [mem_filter, mem_sdiff, mem_nbr]
      exact ⟨fun h => ⟨h.2.1.symm, fun h' => h.2.2 ⟨hy, h'⟩⟩,
        fun h => ⟨mem_live (E.link_in_X (mem_quads.mp hy).1 h.1), h.1.symm, fun k => h.2 k.2⟩⟩
    rw [eq, card_sdiff_of_subset (show E.S.equalPairs f y ⊆ nbr T y from filter_subset _ _),
      E.starts_two hy, (mem_quads.mp hy).2]
  rw [sum_congr rfl two, sum_const, smul_eq_mul, mul_comm]

/-- Euler's identity for the new triangulation. Each deletion removes four
edges and inserts one. The two uncompensated incidences were counted above. -/
theorem result_size : (∑ v, (nbr E.result v).card) + 12 = 6 * Fintype.card ↥(live T X) := by
  have eq := sum_congr (s₁ := univ) rfl fun v _ => E.result_deg v
  rw [sum_add_distrib, sum_coe_sort (live T X) (fun v => (E.losses v).card),
    E.losses_sum, sum_coe_sort (live T X) (fun v => (nbr T v).card)] at eq
  have removed : (∑ y ∈ quads T X, (nbr T y).card) = (quads T X).card * 4 := by
    rw [sum_congr rfl (fun y hy => (mem_quads.mp hy).2), sum_const, smul_eq_mul]
  have size := E.S.size
  rw [← sum_add_sum_compl (quads T X), removed] at size
  rw [Fintype.card_coe]
  have card := card_add_card_compl (quads T X)
  unfold live at *
  omega

end FourFaces

end SimpleGraph.Contacts
