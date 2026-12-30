/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.MatrixCount

/-!
# Many small branch sets

A complete minor gives a labeling by t labels. At least half of the
fibers have at most 2m vertices when the graph has tm vertices. Each
pair of such fibers needs a matrix entry of the specified color. Use
pairs crossing two disjoint sets of labels so that all blocks are disjoint.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace MatrixCount

variable {V : Type} [Fintype V] {t m l : ℕ}

def fiber (f : V → Fin t) (i : Fin t) : Finset V :=
  univ.filter fun v => f v = i

@[simp] theorem mem_fiber {f : V → Fin t} {i : Fin t} {v : V} :
    v ∈ fiber f i ↔ f v = i := by simp [fiber]

theorem light (f : V → Fin t) (order : Fintype.card V = t * m) (hm : 0 < m) :
    ∃ A B : Finset (Fin t), Disjoint A B ∧ t / 4 ≤ A.card ∧ t / 4 ≤ B.card ∧
      (∀ i ∈ A, (fiber f i).card ≤ 2 * m) ∧ (∀ j ∈ B, (fiber f j).card ≤ 2 * m) := by
  let S := univ.filter fun i => (fiber f i).card ≤ 2 * m
  have large (i : Fin t) (hi : i ∈ Sᶜ) : 2 * m ≤ (fiber f i).card := by
    exact le_of_not_ge (fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩))
  have count : (2 * Sᶜ.card) * m ≤ t * m := by
    have le := sum_le_sum large
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at le
    unfold fiber at le
    rw [sum_card_fiberwise_eq_card_filter] at le
    have bound := le.trans (card_le_univ _)
    rw [order, ← Nat.mul_assoc, Nat.mul_comm Sᶜ.card] at bound
    exact bound
  have low := Nat.le_of_mul_le_mul_right count hm
  have split := card_add_card_compl S
  rw [Fintype.card_fin] at split
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq (show t / 4 ≤ S.card by omega)
  refine ⟨A, S \ A, (Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h), size.ge, ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset sub]; omega
  · exact fun i hi => (mem_filter.mp (sub hi)).2
  exact fun j hj => (mem_filter.mp (mem_sdiff.mp hj).1).2

/-- All ordered pairs of vertices between the two given fibers. -/
def cells (f : V → Fin t) (i j : Fin t) : Finset (V × V) :=
  (fiber f i ×ˢ fiber f j) ∪ (fiber f j ×ˢ fiber f i)

theorem mem_cells {f : V → Fin t} {i j : Fin t} {x : V × V} :
    x ∈ cells f i j ↔ (f x.1 = i ∧ f x.2 = j) ∨ (f x.1 = j ∧ f x.2 = i) := by
  simp [cells]

theorem cells_size (f : V → Fin t) {i j : Fin t}
    (hi : (fiber f i).card ≤ 2 * m) (hj : (fiber f j).card ≤ 2 * m) :
    (cells f i j).card ≤ 8 * m ^ 2 := by
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul hi hj) (Nat.mul_le_mul hj hi)).trans_eq (by ring)

theorem separated (f : V → Fin t) {A B : Finset (Fin t)} (disj : Disjoint A B)
    (i j : ↥A × ↥B) (ne : i ≠ j) :
    Disjoint (cells f i.1 i.2) (cells f j.1 j.2) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  have diff : i.1.val ≠ j.2.val :=
    fun e => disjoint_left.mp disj i.1.property (e.symm ▸ j.2.property)
  rcases mem_cells.mp hx with ⟨e, d⟩ | ⟨d, e⟩ <;>
    rcases mem_cells.mp hy with ⟨r, s⟩ | ⟨s, r⟩
  · exact ne (Prod.ext (Subtype.ext (e.symm.trans r)) (Subtype.ext (d.symm.trans s)))
  · exact diff (e.symm.trans s)
  · exact diff (e.symm.trans s)
  exact ne (Prod.ext (Subtype.ext (e.symm.trans r)) (Subtype.ext (d.symm.trans s)))

/-- A necessary condition for a complete minor with these labels.
For every two labels there must be a matrix entry of color c between them. -/
def complete (f : V → Fin t) (c : Bool) : Finset (V × V → Bool) :=
  univ.filter fun a => ∀ i j : Fin t, i ≠ j → ∃ x ∈ cells f i j, a x = c

theorem few_complete (f : V → Fin t) (c : Bool)
    (order : Fintype.card V = t * m) (hm : 0 < m)
    (room : 2 ^ (8 * m ^ 2) * l ≤ t / 4 * (t / 4)) :
    (complete f c).card * 2 ^ l ≤ Fintype.card (V × V → Bool) := by
  obtain ⟨A, B, disj, hA, hB, boundA, boundB⟩ := light f order hm
  let blocks := fun i : ↥A × ↥B => cells f i.1 i.2
  have sub : complete f c ⊆ hits blocks c univ := by
    intro a ha
    refine mem_hits.mpr ?_
    intro i _
    have ne : i.1.val ≠ i.2.val :=
      fun e => disjoint_left.mp disj i.1.property (e.symm ▸ i.2.property)
    exact (mem_filter.mp ha).2 _ _ ne
  refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    (sparse blocks (separated f disj) c univ (l := l) (B := 2 ^ (8 * m ^ 2))
      (Nat.pow_pos (by decide)) ?_ ?_)
  · intro i _
    exact Nat.pow_le_pow_right (by decide) (cells_size f
      (boundA _ i.1.property) (boundB _ i.2.property))
  rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  exact room.trans (Nat.mul_le_mul hA hB)

set_option maxHeartbeats 600000 in
/-- Avoid all labelings, for both colors at once. -/
theorem matrix (V : Type) [Fintype V] (order : Fintype.card V = t * m) (hm : 0 < m)
    (room : 2 ^ (8 * m ^ 2) * l ≤ t / 4 * (t / 4))
    (tests : t ^ (t * m) * 2 < 2 ^ l) :
    ∃ a : V × V → Bool, ∀ (f : V → Fin t) (c : Bool), a ∉ complete f c := by
  have count : Fintype.card ((V → Fin t) × Bool) < 2 ^ l := by
    rwa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, order]
  obtain ⟨a, ha⟩ := avoid (fun p : (V → Fin t) × Bool => complete p.1 p.2)
    count (fun p => few_complete p.1 p.2 order hm room)
  exact ⟨a, fun f c => ha (f, c)⟩

end MatrixCount

end SimpleGraph.Contacts
