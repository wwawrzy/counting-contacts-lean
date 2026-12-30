/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Distance spheres

In a connected graph of maximum degree at most d, the sphere of
radius n around a given vertex has at most d^n vertices. We use
this estimate in the star-or-path argument.
-/

open scoped BigOperators

namespace SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The finite set of vertices at distance exactly `n` from `root`. -/
noncomputable def distanceSphere [Fintype V] (G : SimpleGraph V) (root : V) (n : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => G.dist root v = n

@[simp]
lemma mem_distanceSphere [Fintype V] {root v : V} {n : ℕ} :
    v ∈ G.distanceSphere root n ↔ G.dist root v = n := by
  classical
  simp [distanceSphere]

/-- A reachable vertex at positive distance has an adjacent predecessor whose distance from the
root is one less.  The predecessor is the penultimate vertex of a shortest path. -/
lemma Reachable.exists_adj_dist_eq_pred {root v : V} (hreach : G.Reachable root v)
    {n : ℕ} (hdist : G.dist root v = n + 1) :
    ∃ u, G.Adj u v ∧ G.dist root u = n := by
  obtain ⟨p, hp_path, hp_length⟩ := hreach.exists_path_of_dist
  have hp_not_nil : ¬ p.Nil := by
    rw [Walk.not_nil_iff_lt_length, hp_length, hdist]
    omega
  refine ⟨p.penultimate, p.adj_penultimate hp_not_nil, ?_⟩
  have hsub : p.dropLast.IsSubwalk p := by
    exact p.isSubwalk_take (p.length - 1)
  have hdrop := length_eq_dist_of_subwalk hp_length hsub
  rw [← hdrop, Walk.length_dropLast, hp_length, hdist]
  omega

open scoped Classical in
/-- Every vertex in distance sphere `n + 1` is adjacent to a vertex in sphere `n`. -/
lemma distanceSphere_succ_subset_biUnion [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Preconnected) (root : V) (n : ℕ) :
    G.distanceSphere root (n + 1) ⊆
      (G.distanceSphere root n).biUnion (fun v => G.neighborFinset v) := by
  intro v hv
  obtain ⟨u, huv, hu⟩ :=
    (hconn root v).exists_adj_dist_eq_pred (mem_distanceSphere.mp hv)
  rw [Finset.mem_biUnion]
  exact ⟨u, mem_distanceSphere.mpr hu, by simpa using huv⟩

open scoped Classical in
/-- In a preconnected finite graph of maximum degree at most `d`, the exact distance-`n` sphere
around any root has at most `d^n` vertices. -/
lemma distanceSphere_card_le_pow [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Preconnected) {d : ℕ} (hdeg : G.maxDegree ≤ d)
    (root : V) (n : ℕ) :
    (G.distanceSphere root n).card ≤ d ^ n := by
  induction n with
  | zero =>
      calc
        (G.distanceSphere root 0).card ≤ ({root} : Finset V).card := by
          apply Finset.card_le_card
          intro v hv
          have hvzero : G.dist root v = 0 := mem_distanceSphere.mp hv
          have hrv : root = v := (hconn root v).dist_eq_zero_iff.mp hvzero
          simp [hrv]
        _ = d ^ 0 := by simp
  | succ n ih =>
      calc
        (G.distanceSphere root (n + 1)).card
            ≤ ((G.distanceSphere root n).biUnion
                (fun v => G.neighborFinset v)).card :=
              Finset.card_le_card (distanceSphere_succ_subset_biUnion hconn root n)
        _ ≤ (G.distanceSphere root n).card * d :=
              Finset.card_biUnion_le_card_mul _ _ d (by
                intro v hv
                rw [card_neighborFinset_eq_degree]
                exact (G.degree_le_maxDegree v).trans hdeg)
        _ ≤ d ^ n * d := Nat.mul_le_mul_right d ih
        _ = d ^ (n + 1) := by rw [pow_succ]

end SimpleGraph
