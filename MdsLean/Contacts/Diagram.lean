/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Components
import MdsLean.Contacts.Pieces
import MdsLean.Contacts.RingCode
import MdsLean.Contacts.Planarity

/-!
# Reading the diagrams of Lemmas 2.1 and 2.2

The lists of neighbors describe exactly the edges that are drawn.
A separate completion of the outer face certifies planarity. The
parent of each nonroot vertex specifies the displayed forest edge.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram

/-- Adjacency in the diagram and in a completion of its outside face. -/
structure Panel (n : ℕ) where
  neighbors : Fin n → List (Fin n)
  rings : Fin n → List (Fin n)
  valid : RingCode.Valid rings
  reverse : ∀ i j, j ∈ neighbors i → i ∈ neighbors j
  sub : ∀ i j, j ∈ neighbors i → j ∈ rings i

variable {n q : ℕ}

def Panel.graph (D : Panel n) : SimpleGraph (Fin n) where
  Adj i j := j ∈ D.neighbors i
  symm _ _ := D.reverse _ _
  loopless := ⟨fun i h => (D.valid.1 i).1 (D.sub i i h)⟩

theorem Panel.planar (D : Panel n) : D.graph.IsPlanar := by
  apply plane_iff_isPlanar.mp
  exact fun _ => ⟨D.valid.graph, fun i j => D.sub i j, ⟨D.valid.sphere⟩⟩

/-- The vertex colors, one root per color, and the oriented tree edges. -/
structure Trees (D : Panel n) (q : ℕ) where
  color : Fin n → Fin q
  root : Fin q → Fin n
  parent : Fin n → Fin n
  height : Fin n → ℕ
  onto : ∀ c, color (root c) = c
  same : ∀ i, color (parent i) = color i
  fixed : ∀ c, parent (root c) = root c
  step : ∀ i, i ≠ root (color i) → parent i ∈ D.neighbors i ∧ height (parent i) < height i

namespace Trees

variable {D : Panel n} (T : Trees D q)

def forest : Forest D.graph T.color (univ.image T.root) where
  up := T.parent
  ht := T.height
  same := T.same
  root i hi := by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hi
    exact T.fixed c
  step i hi := T.step i fun e => hi (mem_image.mpr ⟨T.color i, mem_univ _, e.symm⟩)

def colorClass {V C : Type} [Fintype V] (f : V → C) (c : C) : Finset V :=
  univ.filter fun i => f i = c

/-- Each of the displayed trees spans its color class. -/
theorem spans (c : Fin q) : (T.forest.restricted (colorClass T.color c)).IsTree := by
  have count : (univ.image T.root).card = Fintype.card (Fin q) := by
    rw [card_image_of_injective _ (Function.LeftInverse.injective T.onto), card_univ]
  have reps (k : Fin q) : ∃ v ∈ univ.image T.root, T.color v = k :=
    ⟨T.root k, mem_image.mpr ⟨k, mem_univ _, rfl⟩, T.onto k⟩
  exact (T.forest.spanning_tree count reps c).2

/-- The displayed tree edges alone certify that the partition is connected. -/
theorem parts : Parts D.graph T.color := by
  refine parts_of_propagate (fun c => ⟨T.root c, T.onto c⟩) ?_
  intro p x y same hx step
  have rep (i) : (T.forest.rep i).val = T.root (T.color i) := by
    have e := T.forest.rep_label i
    obtain ⟨c, _, eq⟩ := mem_image.mp (T.forest.rep i).property
    rw [← eq, T.onto] at e
    exact eq.symm.trans (congrArg T.root e)
  have eq : T.forest.rep x = T.forest.rep y := Subtype.ext (by rw [rep, rep, same])
  refine T.forest.pieces.propagate eq hx ?_
  intro u v e
  exact step u v ((T.forest.rep_label u).symm.trans
    ((congrArg (fun z => T.color z.val) e).trans (T.forest.rep_label v)))

end Trees

end Diagram

end SimpleGraph.Contacts
