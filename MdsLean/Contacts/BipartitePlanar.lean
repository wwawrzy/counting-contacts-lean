/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Planarity
import MdsLean.Contacts.BetweenEdges

/-!
# The two planar edge bounds in the proof of Theorem 1.2

The bipartite graph on X and Y has exactly the edges between X and Y.
Its two parts are specified by IsBipartiteWith. We prove the standard
bipartite bound by completing to a triangulation and counting oriented
faces. The ordinary planar bound follows by completing the graph as well.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}

/-- The spanning graph with precisely the edges between X and Y. -/
def crossGraph (G : SimpleGraph V) (X Y : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y))
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem crossGraph_le (G : SimpleGraph V) (X Y : Finset V) : crossGraph G X Y ≤ G :=
  fun _ _ h => h.1

theorem crossGraph_bipartite (G : SimpleGraph V) (disj : Disjoint X Y) :
    (crossGraph G X Y).IsBipartiteWith (X : Set V) (Y : Set V) where
  disjoint := Set.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp disj hx hy
  mem_of_adj _ _ h := h.2.imp_right And.symm

variable [Fintype V]

theorem crossGraph_edges (G : SimpleGraph V) (X Y : Finset V) :
    (crossGraph G X Y).edgeFinset = edgesBetween G X Y := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, mem_edgesBetween]
    rfl

/-- All the edges of a bipartite graph lie between its two sides. -/
theorem bipartite_edges (h : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    G.edgeFinset = edgesBetween G X Y := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, mem_edgesBetween]
    exact ⟨fun e => ⟨e, (h.mem_of_adj e).imp_right And.symm⟩, And.left⟩

/-- The degree sum counts each edge twice. -/
theorem degree_edge_count (G : SimpleGraph V) :
    (∑ x, (nbr G x).card) = 2 * G.edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun x _ => card_nbr _ x

/-- A simple planar graph has at most 3n − 6 edges for n ≥ 3. -/
theorem planar_edges (hG : G.IsPlanar) (hn : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  have bound := (plane_iff_isPlanar.mpr hG hn).size
  rw [degree_edge_count] at bound
  omega

/-- A bipartite planar graph on the two sides X and Xᶜ has at most
2n − 4 edges for n ≥ 3. The sides may contain isolated vertices. -/
theorem bipartite_planar_edges (hG : G.IsPlanar)
    (h : G.IsBipartiteWith (X : Set V) ((Xᶜ : Finset V) : Set V))
    (hn : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  rw [bipartite_edges h, edgesBetween_card _ _ _ disjoint_compl_right]
  obtain ⟨T, le, ⟨S⟩⟩ := plane_iff_isPlanar.mpr hG hn
  exact (Nat.add_le_add_right (arcs_mono le X Xᶜ) 4).trans (S.cut_bound X)

/-- Apply the bipartite edge bound to the planar subgraph with sides X and Y. -/
theorem planar_cut_edges (hG : G.IsPlanar) (X : Finset V) (hn : 3 ≤ Fintype.card V) :
    (edgesBetween G X Xᶜ).card + 4 ≤ 2 * Fintype.card V := by
  have planar := hG.mono (crossGraph_le G X Xᶜ)
  have bipartite := crossGraph_bipartite G (show Disjoint X Xᶜ from disjoint_compl_right)
  rw [← crossGraph_edges]
  exact bipartite_planar_edges planar bipartite hn

end SimpleGraph.Contacts
