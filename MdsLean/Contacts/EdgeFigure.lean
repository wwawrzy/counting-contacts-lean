/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Diagram

/-!
# The forest edge xz in Lemma 2.1

Vertices 0 and 1 are x and z. Vertices 2 through 9 are u₁ through u₈.
In the completed graph only the outer face is subdivided. Neither
neighborhood at the selected edge changes.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Edge

def neighbors (i : Fin 10) : List (Fin 10) :=
  (#v[
    [8, 3, 1, 2, 4, 6],
    [3, 9, 7, 5, 2, 0],
    [4, 0, 1, 5],
    [9, 1, 0, 8],
    [6, 0, 2],
    [2, 1, 7],
    [8, 0, 4],
    [5, 1, 9],
    [3, 0, 6],
    [7, 1, 3]] : Vector (List (Fin 10)) 10).get i

def rings (i : Fin 10) : List (Fin 10) :=
  (#v[
    [8, 3, 1, 2, 4, 6],
    [3, 9, 7, 5, 2, 0],
    [4, 0, 1, 5],
    [9, 1, 0, 8, 4],
    [6, 0, 2, 5, 7, 9, 3, 8],
    [2, 1, 7, 4],
    [8, 0, 4],
    [5, 1, 9, 4],
    [3, 0, 6, 4],
    [7, 1, 3, 4]] : Vector (List (Fin 10)) 10).get i

def panel : Panel 10 where
  neighbors := neighbors
  rings := rings
  valid := by decide +kernel
  reverse := by decide +kernel
  sub := by decide +kernel

def trees : Trees panel 4 where
  color := (#v[0, 0, 1, 2, 1, 1, 0, 3, 2, 3] : Vector (Fin 4) 10).get
  root := (#v[0, 2, 3, 7] : Vector (Fin 10) 4).get
  parent := (#v[0, 0, 2, 3, 2, 2, 0, 7, 3, 7] : Vector (Fin 10) 10).get
  height := (#v[0, 1, 0, 0, 1, 1, 1, 0, 1, 1] : Vector ℕ 10).get
  onto := by decide
  same := by decide
  fixed := by decide
  step := by decide +kernel

/-- The two incident faces are xzu₁ and zxu₂. The four indicated
vertices are precisely the centers of closed neighborhoods containing
both ends of this forest edge. -/
theorem incident :
    trees.forest.up 1 = 0 ∧ panel.graph.Adj 1 0 ∧
    panel.valid.sphere.next 0 1 = 2 ∧ panel.valid.sphere.next 1 0 = 3 ∧
    ∀ v, ((0 ∈ insert v (nbr panel.graph v) ∧ 1 ∈ insert v (nbr panel.graph v)) ↔
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) := by
  refine ⟨rfl, (by decide : (0 : Fin 10) ∈ neighbors 1),
    (by decide : RingCode.next rings 0 1 = 2),
    (by decide : RingCode.next rings 1 0 = 3), ?_⟩
  simp only [mem_insert, mem_nbr]
  change ∀ v, ((0 = v ∨ 0 ∈ neighbors v) ∧ (1 = v ∨ 1 ∈ neighbors v) ↔ _)
  decide +kernel

/-- The extra edges used for the completion avoid the ends of xz. -/
theorem unchanged (i : Fin 10) (hi : i = 0 ∨ i = 1) :
    nbr panel.graph i = nbr panel.valid.graph i := by
  ext j
  rw [mem_nbr, mem_nbr]
  change j ∈ neighbors i ↔ j ∈ rings i
  rcases hi with rfl | rfl <;> rfl

end Diagram.Edge

end SimpleGraph.Contacts
