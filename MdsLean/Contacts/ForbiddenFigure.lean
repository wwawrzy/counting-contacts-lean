/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.StarPath
import MdsLean.Contacts.BipartitePlanar

/-!
# The excluded graphs in the illustration before Lemma 4.3

Vertices in the upper row are on the left of the disjoint sum.
The lower row lies on the right. Every pair of vertices in opposite
rows is joined, and panel b also has the path along the lower row.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Forbidden

variable {k n : ℕ}

/-- All edges drawn in a panel. Only panel b has the extra path. -/
def drawn (path : Bool) : Fin k ⊕ Fin n → Fin k ⊕ Fin n → Bool
  | .inl _, .inl _ => false
  | .inr i, .inr j => path && (decide (i.val + 1 = j.val) || decide (j.val + 1 = i.val))
  | _, _ => true

/-- Panel a has all cross edges and no edges within either row. -/
theorem first (i j : Fin k ⊕ Fin n) :
    (completeBipartiteGraph (Fin k) (Fin n)).Adj i j ↔ drawn false i j = true := by
  cases i <;> cases j <;> simp [completeBipartiteGraph, drawn]

/-- Panel b has independent upper vertices joined to every vertex of a path. -/
theorem second (i j : Fin (k + 1) ⊕ Fin n) :
    (fanGraph k n).Adj i j ↔ drawn true i j = true := by
  rcases i with i | i <;> rcases j with j | j
  · exact ⟨fun h => h.elim, fun h => by simp [drawn] at h⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · change (pathGraph n).Adj i j ↔ _
    rw [pathGraph_adj]
    simp [drawn]

/-- Count the displayed incidences on both sides of each edge. -/
def incidences (k n : ℕ) (path : Bool) : ℕ :=
  ∑ i : Fin k ⊕ Fin n, (univ.filter fun j => drawn path i j = true).card

theorem count {G : SimpleGraph (Fin k ⊕ Fin n)} {path : Bool}
    (matchEdges : ∀ i j, G.Adj i j ↔ drawn path i j = true) :
    (∑ i, (nbr G i).card) = incidences k n path := by
  apply sum_congr rfl
  intro i _
  congr 1
  ext j
  rw [mem_nbr, mem_filter, and_iff_right (mem_univ _)]
  exact matchEdges i j

/-- With s = 1 and n = 5, panel a has 15 edges. -/
theorem fifteen : (completeBipartiteGraph (Fin 3) (Fin 5)).edgeFinset.card = 15 := by
  have eq := count (k := 3) (n := 5) first
  rw [degree_edge_count] at eq
  have value : incidences 3 5 false = 30 := by decide +kernel
  omega

/-- With the same s and n, panel b has ten cross edges and four path edges. -/
theorem fourteen : (fanGraph 1 5).edgeFinset.card = 14 := by
  have eq := count (k := 1 + 1) (n := 5) (second (k := 1))
  rw [degree_edge_count] at eq
  have value : incidences (1 + 1) 5 true = 28 := by decide +kernel
  omega

end Diagram.Forbidden

end SimpleGraph.Contacts
