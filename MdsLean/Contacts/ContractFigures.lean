/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Diagram
import MdsLean.Contacts.SplitLink

/-!
# The two contractions of yu in Lemma 2.2

In each diagram y is 0, u is 1, and vᵢ is i + 1. Compare both panels
edge by edge. The new edges are uv₂ and uv₃. In the second case the
old neighbors of y other than u form the path v₁, v₂, v₃, v₄. We check
the particular extension of these two parts shown in the diagram.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram

theorem contracted_edges {n : ℕ} (D : Panel n) {y u : Fin n} (e : D.graph.Adj y u)
    (right : Fin n → List (Fin n))
    (check : ∀ i j, i ≠ y → j ≠ y →
      (i ≠ j ∧ (j ∈ D.neighbors i ∨ (i = u ∧ j ∈ D.neighbors y) ∨
        (j = u ∧ i ∈ D.neighbors y)) ↔ j ∈ right i))
    (i j : Others y) :
    (shrink D.graph (into e.ne.symm)).Adj i j ↔ j.val ∈ right i.val := by
  rw [← check i.val j.val i.property j.property]
  have pre (x : Fin n) (w : Others y) (h : into e.ne.symm x = w) :
      x = w.val ∨ x = y ∧ w.val = u := by
    by_cases hx : x = y
    · subst x
      rw [into_self] at h
      exact .inr ⟨rfl, congrArg Subtype.val h.symm⟩
    exact .inl (congrArg Subtype.val ((into_rest e.ne.symm ⟨x, hx⟩).symm.trans h))
  have move (w : Others y) (h : w.val = u) : into e.ne.symm y = w :=
    (into_self e.ne.symm).trans (Subtype.ext h.symm)
  constructor
  · rintro ⟨ne, a, b, x, z, edge⟩
    refine ⟨fun h => ne (Subtype.ext h), ?_⟩
    rcases pre a i x with rfl | ⟨rfl, hi⟩ <;> rcases pre b j z with rfl | ⟨rfl, hj⟩
    · exact .inl edge
    · exact .inr (.inr ⟨hj, edge.symm⟩)
    · exact .inr (.inl ⟨hi, edge⟩)
    exact (edge.ne rfl).elim
  · rintro ⟨ne, h⟩
    refine ⟨fun eq => ne (congrArg Subtype.val eq), ?_⟩
    rcases h with old | ⟨hi, hx⟩ | ⟨hj, hx⟩
    · exact ⟨_, _, into_rest _ i, into_rest _ j, old⟩
    · exact ⟨_, _, move i hi, into_rest _ j, hx⟩
    exact ⟨_, _, into_rest _ i, move j hj, D.reverse _ _ hx⟩

/-- The general contraction lemma uses classical equality on the old
vertex type. The finite examples also have computable equality. -/
theorem same_k {V C : Type} (G : SimpleGraph V) (f : V → C) (x : V)
    {a b : Fintype V} : @k V C a G f x = @k V C b G f x := by
  rw [Subsingleton.elim a b]

namespace CaseOne

def neighbors (i : Fin 7) : List (Fin 7) :=
  (#v[
    [4, 5, 1, 2, 3],
    [5, 6, 2, 0],
    [3, 0, 1, 6],
    [4, 0, 2],
    [5, 0, 3],
    [6, 1, 0, 4],
    [2, 1, 5]] : Vector (List (Fin 7)) 7).get i

def rings (i : Fin 7) : List (Fin 7) :=
  (#v[
    [4, 5, 1, 2, 3],
    [5, 6, 2, 0],
    [3, 0, 1, 6],
    [4, 0, 2, 6],
    [5, 0, 3, 6],
    [6, 1, 0, 4],
    [2, 1, 5, 4, 3]] : Vector (List (Fin 7)) 7).get i

def panel : Panel 7 where
  neighbors := neighbors
  rings := rings
  valid := by decide +kernel
  reverse := by decide +kernel
  sub := by decide +kernel

def trees : Trees panel 4 where
  color := (#v[0, 0, 1, 2, 2, 3, 0] : Vector (Fin 4) 7).get
  root := (#v[1, 2, 3, 5] : Vector (Fin 7) 4).get
  parent := (#v[1, 1, 2, 3, 3, 5, 1] : Vector (Fin 7) 7).get
  height := (#v[1, 0, 0, 0, 1, 0, 1] : Vector ℕ 7).get
  onto := by decide
  same := by decide
  fixed := by decide
  step := by decide +kernel

/-- The lists in panel b). The index of the removed vertex is unused. -/
def right (i : Fin 7) : List (Fin 7) :=
  (#v[
    [],
    [2, 3, 4, 5, 6],
    [1, 3, 6],
    [1, 2, 4],
    [1, 3, 5],
    [1, 4, 6],
    [1, 2, 5]] : Vector (List (Fin 7)) 7).get i

theorem edge : panel.graph.Adj 0 1 := (by decide : (1 : Fin 7) ∈ neighbors 0)

abbrev kept := Others (0 : Fin 7)

abbrev result := shrink panel.graph (into edge.ne.symm)

theorem contracted (i j : kept) : result.Adj i j ↔ j.val ∈ right i.val :=
  contracted_edges panel edge right (by decide +kernel) i j

theorem new_edges (i j : kept) :
    (result.Adj i j ∧ ¬panel.graph.Adj i.val j.val ↔
      (i.val = 1 ∧ (j.val = 3 ∨ j.val = 4)) ∨ (j.val = 1 ∧ (i.val = 3 ∨ i.val = 4))) := by
  rw [contracted]
  exact (by decide +kernel : ∀ a b, (b ∈ right a ∧ b ∉ neighbors a ↔
    (a = 1 ∧ (b = 3 ∨ b = 4)) ∨ (b = 1 ∧ (a = 3 ∨ a = 4)))) i.val j.val

/-- The color does not change on any remaining vertex. -/
theorem contacts :
    Parts result (fun i : kept => trees.color i.val) ∧
      ∀ i : kept, k panel.graph trees.color i.val ≤
        k result (fun j : kept => trees.color j.val) i := by
  obtain ⟨P, h⟩ := merge_shrink trees.parts edge rfl
  exact ⟨P, fun i => (h i).trans_eq (same_k _ _ _)⟩

end CaseOne

namespace CaseTwo

def neighbors (i : Fin 9) : List (Fin 9) :=
  (#v[
    [4, 5, 1, 2, 3],
    [5, 7, 6, 2, 0],
    [3, 0, 1, 6],
    [8, 4, 0, 2],
    [5, 0, 3, 8],
    [7, 1, 0, 4],
    [2, 1, 7],
    [6, 1, 5],
    [4, 3]] : Vector (List (Fin 9)) 9).get i

def rings (i : Fin 9) : List (Fin 9) :=
  (#v[
    [4, 5, 1, 2, 3],
    [5, 7, 6, 2, 0],
    [3, 0, 1, 6],
    [8, 4, 0, 2, 6],
    [5, 0, 3, 8, 6],
    [7, 1, 0, 4, 6],
    [2, 1, 7, 5, 4, 8, 3],
    [6, 1, 5],
    [4, 3, 6]] : Vector (List (Fin 9)) 9).get i

def panel : Panel 9 where
  neighbors := neighbors
  rings := rings
  valid := by decide +kernel
  reverse := by decide +kernel
  sub := by decide +kernel

def trees : Trees panel 2 where
  color := (#v[0, 1, 1, 1, 1, 1, 1, 1, 1] : Vector (Fin 2) 9).get
  root := (#v[0, 1] : Vector (Fin 9) 2).get
  parent := (#v[0, 1, 1, 2, 3, 4, 1, 1, 3] : Vector (Fin 9) 9).get
  height := (#v[0, 0, 1, 2, 3, 4, 1, 1, 3] : Vector ℕ 9).get
  onto := by decide
  same := by decide
  fixed := by decide
  step := by decide +kernel

/-- The lists in panel b). The index of the removed vertex is unused. -/
def right (i : Fin 9) : List (Fin 9) :=
  (#v[
    [],
    [2, 3, 4, 5, 6, 7],
    [1, 3, 6],
    [1, 2, 4, 8],
    [1, 3, 5, 8],
    [1, 4, 7],
    [1, 2, 7],
    [1, 5, 6],
    [3, 4]] : Vector (List (Fin 9)) 9).get i

theorem edge : panel.graph.Adj 0 1 := (by decide : (1 : Fin 9) ∈ neighbors 0)

abbrev kept := Others (0 : Fin 9)

abbrev result := shrink panel.graph (into edge.ne.symm)

theorem contracted (i j : kept) : result.Adj i j ↔ j.val ∈ right i.val :=
  contracted_edges panel edge right (by decide +kernel) i j

theorem new_edges (i j : kept) :
    (result.Adj i j ∧ ¬panel.graph.Adj i.val j.val ↔
      (i.val = 1 ∧ (j.val = 3 ∨ j.val = 4)) ∨ (j.val = 1 ∧ (i.val = 3 ∨ i.val = 4))) := by
  rw [contracted]
  exact (by decide +kernel : ∀ a b, (b ∈ right a ∧ b ∉ neighbors a ↔
    (a = 1 ∧ (b = 3 ∨ b = 4)) ∨ (b = 1 ∧ (a = 3 ∨ a = 4)))) i.val j.val

/-- Before identifying y with u, join v₅ and v₆ to u, and v₇ to v₂.
After identification the old color of y describes the first new part. -/
def split : Trees panel 2 where
  color := (#v[0, 0, 1, 1, 1, 1, 0, 0, 1] : Vector (Fin 2) 9).get
  root := (#v[1, 2] : Vector (Fin 9) 2).get
  parent := (#v[1, 1, 2, 2, 3, 4, 1, 1, 3] : Vector (Fin 9) 9).get
  height := (#v[1, 0, 0, 1, 2, 3, 1, 1, 2] : Vector ℕ 9).get
  onto := by decide
  same := by decide
  fixed := by decide
  step := by decide +kernel

theorem open_path : OpenLink panel.graph 0 1 := by
  have adj : ∀ i : Fin 9, 1 ≤ i.val → i.val ≤ 5 → i ∈ neighbors 0 := by decide
  refine ⟨2, adj 2 (by decide) (by decide), by decide, ?_⟩
  intro p h step z hz ne
  have h3 := step 2 3 (adj _ (by decide) (by decide)) (by decide)
    (adj _ (by decide) (by decide)) (by decide) (by decide : (3 : Fin 9) ∈ neighbors 2) h
  have h4 := step 3 4 (adj _ (by decide) (by decide)) (by decide)
    (adj _ (by decide) (by decide)) (by decide) (by decide : (4 : Fin 9) ∈ neighbors 3) h3
  have h5 := step 4 5 (adj _ (by decide) (by decide)) (by decide)
    (adj _ (by decide) (by decide)) (by decide) (by decide : (5 : Fin 9) ∈ neighbors 4) h4
  have cases : ∀ i, i ∈ neighbors 0 → i ≠ 1 → i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases cases z hz ne with rfl | rfl | rfl | rfl
  · exact h
  · exact h3
  · exact h4
  exact h5

theorem singleton : ∀ z, trees.color z = trees.color 0 → z = 0 := by decide

theorem one_part : ∀ z, panel.graph.Adj 0 z → trees.color z = trees.color 1 :=
  (by decide : ∀ z, z ∈ neighbors 0 → trees.color z = trees.color 1)

/-- The displayed partition after the contraction, including the
specified choices at the three vertices off the link. -/
theorem colors (i : kept) :
    (split.color i.val = 0 ↔ i.val = 1 ∨ i.val = 6 ∨ i.val = 7) ∧
    (split.color i.val = 1 ↔ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 8) :=
  (by decide : ∀ j, j ≠ 0 →
    (split.color j = 0 ↔ j = 1 ∨ j = 6 ∨ j = 7) ∧
    (split.color j = 1 ↔ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 8)) i.val i.property

theorem contacts :
    Parts result (fun i : kept => split.color i.val) ∧
      ∀ i : kept, k panel.graph trees.color i.val ≤
        k result (fun j : kept => split.color j.val) i := by
  obtain ⟨P, h⟩ := split_transfer singleton edge one_part open_path split.parts rfl rfl
    (by decide : ∀ i, i ∈ neighbors 0 → i ≠ 1 → split.color i = trees.color 1)
    (by decide) (by decide)
  exact ⟨P, fun i => (h i).trans_eq (same_k _ _ _)⟩

end CaseTwo

end Diagram

end SimpleGraph.Contacts
