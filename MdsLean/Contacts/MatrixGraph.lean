/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Basic
import MdsLean.Contacts.LightFibers
import MdsLean.SimpleGraph.Minor.Defs

/-!
# Dense graphs excluding a complete minor

Use the two colors of the Boolean matrix to make two graphs. Each
unordered pair belongs to at least one of them. A complete minor of
either graph would give a labeling excluded by the matrix count.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace MatrixCount

variable {V : Type} {t m l : ℕ}

/-- An edge has color c if at least one direction has this color. -/
def graph (a : V × V → Bool) (c : Bool) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (a (v, w) = c ∨ a (w, v) = c)
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Label the branch sets of a complete minor by their indices.
Unused vertices may receive any fixed label. -/
theorem label_model {G : SimpleGraph V} (ht : 0 < t)
    (M : MinorModel (completeGraph (Fin t)) G) :
    ∃ f : V → Fin t, ∀ i, ∀ v ∈ M.branchSet i, f v = i := by
  let f (v : V) : Fin t :=
    if h : ∃ i, v ∈ M.branchSet i then h.choose else ⟨0, ht⟩
  refine ⟨f, fun i v hv => ?_⟩
  have h : ∃ j, v ∈ M.branchSet j := ⟨i, hv⟩
  have mem : v ∈ M.branchSet (f v) := by
    rw [show f v = h.choose from dif_pos h]
    exact h.choose_spec
  by_contra ne
  exact Set.disjoint_left.mp (M.disjoint _ _ ne) mem hv

variable [Fintype V]

/-- Every pair of labels on a minor model must have an entry of color c. -/
theorem free {a : V × V → Bool} (ht : 0 < t) (c : Bool)
    (miss : ∀ f : V → Fin t, a ∉ complete f c) : (graph a c).IsKMinorFree t := by
  rintro ⟨M⟩
  obtain ⟨f, same⟩ := label_model ht M
  refine miss f (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  intro i j ne
  obtain ⟨v, hv, w, hw, edge⟩ := M.adjacent i j ne
  have left := same i v hv
  have right := same j w hw
  rcases edge.2 with h | h
  · exact ⟨(v, w), mem_cells.mpr (.inl ⟨left, right⟩), h⟩
  exact ⟨(w, v), mem_cells.mpr (.inr ⟨right, left⟩), h⟩

/-- The two graphs cover the complete graph, so their degrees at
a vertex add up to at least n − 1. -/
theorem cover (a : V × V → Bool) (v : V) :
    Fintype.card V - 1 ≤ (nbr (graph a false) v).card + (nbr (graph a true) v).card := by
  have sub : univ.erase v ⊆ nbr (graph a false) v ∪ nbr (graph a true) v := by
    intro w hw
    have ne := (mem_erase.mp hw).1.symm
    rw [mem_union, mem_nbr, mem_nbr]
    cases h : a (v, w) with
    | false => exact .inl ⟨ne, .inl h⟩
    | true => exact .inr ⟨ne, .inl h⟩
  have count := (card_le_card sub).trans (card_union_le _ _)
  rwa [card_erase_of_mem (mem_univ v), card_univ] at count

/-- One of the two graphs has average degree at least (n − 1)/2.
Both avoid the complete minor. -/
theorem dense_graph (V : Type) [Fintype V] (ht : 0 < t)
    (order : Fintype.card V = t * m) (hm : 0 < m)
    (room : 2 ^ (8 * m ^ 2) * l ≤ t / 4 * (t / 4))
    (tests : t ^ (t * m) * 2 < 2 ^ l) :
    ∃ G : SimpleGraph V, G.IsKMinorFree t ∧
      Fintype.card V * (Fintype.card V - 1) ≤ 2 * ∑ v, (nbr G v).card := by
  obtain ⟨a, miss⟩ := matrix V order hm room tests
  have sum := sum_le_sum (s := univ) (fun v _ => cover a v)
  rw [sum_const, smul_eq_mul, card_univ, sum_add_distrib] at sum
  by_cases h : Fintype.card V * (Fintype.card V - 1) ≤
      2 * ∑ v, (nbr (graph a false) v).card
  · exact ⟨_, free ht false (fun f => miss f false), h⟩
  exact ⟨_, free ht true (fun f => miss f true), by omega⟩

end MatrixCount

end SimpleGraph.Contacts
