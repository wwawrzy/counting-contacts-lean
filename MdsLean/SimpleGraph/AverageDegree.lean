/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Degree and density basics (Diestel §1.2)

We prove that for any finite simple graph `G`:

  `minDegree * |V| <= 2 * |E| <= maxDegree * |V|`

equivalently, the minimum degree is at most the average degree,
which is at most the maximum degree.

The proof uses the handshaking lemma (`sum_degrees_eq_twice_card_edges`)
together with the pointwise bounds `minDegree <= degree v <= maxDegree`.
-/

namespace SimpleGraph

section DegreeAndDensity

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The minimum degree times the number of vertices is at most twice the number of edges. -/
theorem minDegree_mul_card_le_two_mul_card_edges :
    G.minDegree * Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : Finset.univ.sum (fun _ => G.minDegree) ≤ Finset.univ.sum (fun v => G.degree v) :=
    Finset.sum_le_sum (fun v _ => G.minDegree_le_degree v)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  linarith

/-- Twice the number of edges is at most the maximum degree times the number of vertices. -/
theorem two_mul_card_edges_le_maxDegree_mul_card :
    2 * G.edgeFinset.card ≤ G.maxDegree * Fintype.card V := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : Finset.univ.sum (fun v => G.degree v) ≤ Finset.univ.sum (fun _ => G.maxDegree) :=
    Finset.sum_le_sum (fun v _ => G.degree_le_maxDegree v)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  linarith

end DegreeAndDensity

end SimpleGraph
