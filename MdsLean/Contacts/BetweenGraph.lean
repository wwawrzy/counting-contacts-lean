/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts
import MdsLean.Contacts.OutsideNeighbors

/-!
# Theorem 1.4. The edges from the selected vertices to A

Keep just the edges between two disjoint sets R and A and restrict the
vertex set to their union. This graph is a minor. The same edge density
bound applies to it and to the quotient by all parts.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {d : ℕ}
  {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

theorem edges_of_degree_bound (bound : DegreeBound F (2 * d)) (hG : F V G) :
    G.edgeFinset.card ≤ d * Fintype.card V := by
  have limit := bound _ G hG
  rw [degree_edge_count, mul_assoc] at limit
  exact Nat.le_of_mul_le_mul_left limit (by decide : 0 < 2)

omit [Fintype V] in
/-- The graph on R ∪ A with only the edges between R and A, and the
correspondence between those edges and contacts counted from R. -/
theorem between_graph (G : SimpleGraph V) {R A : Finset V} (disj : Disjoint R A) :
    ∃ B : SimpleGraph ↥((R ∪ A : Finset V) : Set V), B.IsMinor G ∧
      (∀ i j, B.Adj i j ↔ s(i.val, j.val) ∈ edgesBetween G R A) ∧
      B.edgeFinset.card = (edgesBetween G R A).card := by
  let W := R ∪ A
  let H := crossGraph G R A
  have le : H ≤ G := crossGraph_le G R A
  have iff_edge (u v) : H.Adj u v ↔ s(u, v) ∈ edgesBetween G R A :=
    (mem_edgesBetween G R A).symm
  have hm : H.IsMinor G := minor_of_map (φ := id) Function.injective_id fun _ _ e => le e
  refine ⟨H.induce (W : Set V), (IsMinor.of_induce H _).trans hm,
    fun i j => iff_edge i.val j.val, ?_⟩
  have left (i) (hi : i ∈ R) : withinSet H W i = withinSet G A i := by
    ext j
    rw [mem_within, iff_edge, mem_edgesBetween, mem_within]
    have := Finset.disjoint_left.mp disj hi
    simp only [W, mem_union]
    tauto
  have right (i) (hi : i ∈ A) : withinSet H W i = withinSet G R i := by
    ext j
    rw [mem_within, iff_edge, mem_edgesBetween, mem_within]
    have := Finset.disjoint_right.mp disj hi
    simp only [W, mem_union]
    tauto
  have sum : arcs H W W = arcs G R A + arcs G A R := by
    change (∑ i ∈ R ∪ A, (withinSet H W i).card) = _
    rw [sum_union disj]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i h => congrArg card (left i h))
      (sum_congr rfl fun i h => congrArg card (right i h))
  rw [arcs_twice, arcs_symm G A R, ← two_mul] at sum
  rw [edgesBetween_card _ _ _ disj]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) sum

/-- Apply the density bound to this graph on exactly |R| + |A| vertices. -/
theorem between_le (hF : MinorClosed F) (bound : DegreeBound F (2 * d))
    (hG : F V G) {R A : Finset V} (disj : Disjoint R A) :
    arcs G R A ≤ d * (R.card + A.card) := by
  obtain ⟨B, hm, _, size⟩ := between_graph G disj
  have h := edges_of_degree_bound bound (hF _ _ _ _ hG hm)
  have order : Fintype.card ↥((R ∪ A : Finset V) : Set V) = R.card + A.card :=
    (Fintype.card_coe (R ∪ A)).trans (card_union_of_disjoint disj)
  rwa [size, edgesBetween_card _ _ _ disj, order] at h

/-- The quotient Q has q vertices, and the degrees add up to twice
its number of edges, which is at most dq. -/
theorem quotient_edges (hF : MinorClosed F) (bound : DegreeBound F (2 * d))
    (hG : F V G) (P : Parts G f) :
    (∑ p, (nbr (shrink G f) p).card) = 2 * (shrink G f).edgeFinset.card ∧
      (shrink G f).edgeFinset.card ≤ d * Fintype.card C :=
  ⟨degree_edge_count _, edges_of_degree_bound bound (hF _ _ _ _ hG (Wagner.quotient_minor P))⟩

end SimpleGraph.Contacts
