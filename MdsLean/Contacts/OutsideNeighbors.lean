/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import MdsLean.Contacts.MarkedNeighbors
import MdsLean.Contacts.LiuWood
import MdsLean.SimpleGraph.Minor.Density

/-!
# Lemma 4.3. Vertices outside A with more than s neighbors in A

Keep exactly k = s + 1 edges per vertex of X and restrict to X ∪ A.
For t > k the side of order t in a K_{k,t} cannot lie in A, and the
argument with marked vertices excludes the reverse orientation.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
  {V : Type} [Fintype V] {G : SimpleGraph V} {s n t : ℕ} {A X : Finset V}

/-- The chosen edges of the bipartite graph. -/
def keepEdges (X : Finset V) (N : V → Finset V) (apart : ∀ x ∈ X, x ∉ N x) : SimpleGraph V where
  Adj x y := (x ∈ X ∧ y ∈ N x) ∨ (y ∈ X ∧ x ∈ N y)
  symm := fun _ _ h => h.symm
  loopless := ⟨fun x h => h.elim (fun h => apart x h.1 h.2) (fun h => apart x h.1 h.2)⟩

/-- Trimming the edges also excludes the other orientation of the forbidden
subgraph. This includes the case k = 1. -/
theorem trim_bipartite (high : ∀ x ∈ X, x ∉ A ∧ s < (nbr G x ∩ A).card)
    (ht : s + 1 < t)
    (few : ∀ K T : Finset V, K ⊆ A → K.card = s + 1 → T ⊆ X →
      (∀ a ∈ K, ∀ b ∈ T, G.Adj a b) → T.card < t) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartiteWith (X : Set V) (A : Set V) ∧
      (∀ x ∈ X, nbr B x ⊆ A ∧ (nbr B x).card = s + 1) ∧
      NoBiclique B (s + 1) t := by
  have pick (x) (hx : x ∈ X) : ∃ K ⊆ nbr G x ∩ A, K.card = s + 1 :=
    exists_subset_card_eq (high x hx).2
  choose! N sub size using pick
  have inA (x) (hx : x ∈ X) (y) (hy : y ∈ N x) := (mem_inter.mp (sub x hx hy)).2
  let B := keepEdges X N fun x hx h => (high x hx).1 (inA x hx x h)
  have le : B ≤ G := by
    rintro a b (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact mem_nbr.mp (mem_inter.mp (sub a ha hb)).1
    exact (mem_nbr.mp (mem_inter.mp (sub b hb ha)).1).symm
  have row (x) (hx : x ∈ X) : nbr B x = N x := by
    ext y
    rw [mem_nbr]
    refine ⟨fun h => ?_, fun h => .inl ⟨hx, h⟩⟩
    rcases h with h | h
    · exact h.2
    exact ((high x hx).1 (inA _ h.1 x h.2)).elim
  have sides : B.IsBipartiteWith (X : Set V) (A : Set V) := by
    refine ⟨Set.disjoint_left.mpr fun x hx => (high x hx).1, ?_⟩
    rintro a b (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact .inl ⟨ha, inA a ha b hb⟩
    exact .inr ⟨inA b hb a ha, hb⟩
  refine ⟨B, le, sides, fun x hx => by rw [row x hx]; exact ⟨inA x hx, size x hx⟩, ?_⟩
  intro K T hk edges
  rcases T.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [card_empty]; omega
  by_cases h : K ⊆ A
  · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < K.card)
    refine few K T h hk ?_ fun a ha b hb => le (edges a ha b hb)
    intro z hz
    rcases sides.mem_of_adj (edges a ha z hz) with h' | h'
    · exact ((high a h'.1).1 (h ha)).elim
    exact h'.2
  obtain ⟨a, ha, hn⟩ := not_subset.mp h
  have hx : a ∈ X := by
    rcases sides.mem_of_adj (edges a ha b hb) with h' | h'
    · exact h'.1
    exact (hn h'.1).elim
  have hsub : T ⊆ nbr B a := fun z hz => mem_nbr.mpr (edges a ha z hz)
  rw [row a hx] at hsub
  exact (card_le_card hsub).trans_lt ((size a hx).trans_lt ht)

/-- Apply the neighborhood bound to the graph on exactly the two sides.
Projection back to V preserves the selected rows and any biclique. -/
theorem liu_wood_on_sides {B : SimpleGraph V} {D : ℕ}
    (density : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.IsMinor B →
      (∑ w, (nbr H w).card) ≤ D * Fintype.card W)
    (free : NoBiclique B (s + 1) t)
    (sides : B.IsBipartiteWith (X : Set V) (A : Set V))
    (rows : ∀ x ∈ X, nbr B x ⊆ A ∧ (nbr B x).card = s + 1) :
    X.card ≤ (D + t * D ^ s) * A.card := by
  have apart (x) (hx : x ∈ X) : x ∉ A := Set.disjoint_left.mp sides.disjoint hx
  let U := A ∪ X
  letI : DecidableEq ↥(U : Set V) := fun i j => Classical.propDecidable (i = j)
  let H := B.induce (U : Set V)
  let L : Finset U := univ.filter fun u => u.val ∈ A
  let Z : Finset U := univ.filter fun u => u.val ∈ X
  have inj : Function.Injective (fun i : U => i.val) := Subtype.val_injective
  have left : L.image Subtype.val = A := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      exact mem_image.mpr ⟨⟨a, mem_union_left _ ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
  have right : Z.image Subtype.val = X := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      exact mem_image.mpr ⟨⟨a, mem_union_right _ ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
  have row (x : U) (hx : x ∈ Z) : (nbr H x ∩ L).card = s + 1 := by
    have r := rows x.val (mem_filter.mp hx).2
    have e : (nbr H x ∩ L).image Subtype.val = nbr B x.val := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        have hi' : H.Adj x i := mem_nbr.mp (mem_inter.mp hi).1
        exact mem_nbr.mpr hi'
      · intro hy
        have ha := r.1 hy
        refine mem_image.mpr ⟨⟨y, mem_union_left _ ha⟩, mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
        · have hy' : B.Adj x.val y := mem_nbr.mp hy
          exact mem_nbr.mpr hy'
        exact mem_filter.mpr ⟨mem_univ _, ha⟩
    exact (card_image_of_injective _ inj).symm.trans ((congrArg Finset.card e).trans r.2)
  have no : NoBiclique H (s + 1) t := by
    intro K T hk edges
    rw [← card_image_of_injective T inj]
    refine free (K.image Subtype.val) _ ((card_image_of_injective _ inj).trans hk) ?_
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact edges x hx y hy
  have hL : L.card = A.card := by rw [← card_image_of_injective L inj, left]
  have hZ : Z.card = X.card := by rw [← card_image_of_injective Z inj, right]
  rw [← hZ, ← hL]
  refine liu_wood (B := H) (fun _ _ W hm => density _ W
    (hm.trans (IsMinor.of_induce B _))) no fun x hx =>
      ⟨?_, (Nat.lt_succ_self _).trans_eq (row x hx).symm⟩
  exact fun e => apart _ (mem_filter.mp hx).2 (mem_filter.mp e).2

/-- The conclusion of Lemma 4.3 for a fixed choice of the constant. -/
def OutsideBound (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s c' : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A : Finset V), F V G →
    (G.induce ((Aᶜ : Finset V) : Set V)).Preconnected →
      (Aᶜ.filter fun x => s < (nbr G x ∩ A).card).card ≤ c' * A.card

/-- Mark common neighbors before trimming. In the graph so obtained,
every row on X has size k, and neither orientation of K_{k,t} occurs. -/
theorem trimmed_minor (hF : MinorClosed F) (hG : F V G)
    (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n))) (h2 : ¬ F _ (fanGraph s n))
    (hA : (G.induce ((Aᶜ : Finset V) : Set V)).Preconnected)
    (high : ∀ x ∈ X, x ∉ A ∧ s < (nbr G x ∩ A).card)
    (ht : s + 1 < t) (big : n ^ n < t) :
    ∃ B : SimpleGraph V, B.IsMinor G ∧ B.IsBipartiteWith (X : Set V) (A : Set V) ∧
      (∀ x ∈ X, nbr B x ⊆ A ∧ (nbr B x).card = s + 1) ∧ NoBiclique B (s + 1) t := by
  have few (K T : Finset V) (hK : K ⊆ A) (hk : K.card = s + 1)
      (hT : T ⊆ X) (edges : ∀ a ∈ K, ∀ b ∈ T, G.Adj a b) : T.card < t := by
    by_contra! h
    obtain ⟨M, sub, size⟩ := exists_subset_card_eq h
    have := marked_neighbors hF hG h1 h2 hA hK hk (fun x hx => (high x (hT (sub hx))).1)
      (fun a ha b hb => edges a ha b (sub hb))
    omega
  obtain ⟨B, le, sides, rows, free⟩ := trim_bipartite high ht few
  exact ⟨B, IsMinor.of_subgraph le, sides, rows, free⟩

/-- Theorem 4.2 (Mader). The edge bound holds with d = 2^(t − 2). -/
theorem mader_edges (hfree : G.IsKMinorFree t) :
    G.edgeFinset.card ≤ maderConst t * Fintype.card V :=
  hfree.edgeFinset_card_le G

/-- A class without a complete bipartite graph has bounded average degree. -/
theorem degree_bound (hF : MinorClosed F) {t : ℕ}
    (h : ¬ F _ (completeBipartiteGraph (Fin t) (Fin n))) :
    DegreeBound F (2 * maderConst (t + n)) := by
  intro V _ G hG
  have hfree : G.IsKMinorFree (t + n) := by
    intro hm
    have h1 : (completeBipartiteGraph (Fin t) (Fin n)).IsMinor (completeGraph (Fin (t + n))) :=
      minor_of_map (φ := finSumFinEquiv) finSumFinEquiv.injective
        fun a b hab e => hab.ne (finSumFinEquiv.injective e)
    exact h (hF _ _ _ _ hG (h1.trans hm))
  have h2 := mader_edges hfree
  rw [show (∑ w, (nbr G w).card) = 2 * G.edgeFinset.card by
    simpa only [card_nbr] using G.sum_degrees_eq_twice_card_edges, mul_assoc]
  exact Nat.mul_le_mul_left 2 h2

/-- Lemma 4.3 with the two constants used in Theorem 1.4.
All minors of the trimmed graph have average degree at most 2d. -/
theorem outside_density (hF : MinorClosed F)
    (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n))) (h2 : ¬ F _ (fanGraph s n)) :
    ∃ c' d : ℕ, OutsideBound F s c' ∧ 1 ≤ d ∧ DegreeBound F (2 * d) := by
  let k := s + 1
  let t := n ^ n + k + 1
  have ht : s + 1 < t := by unfold t k; omega
  have big : n ^ n < t := by unfold t; omega
  have trimmed (W : Type) [Fintype W] (H : SimpleGraph W) (U : Finset W) (hH : F W H)
      (hU : (H.induce ((Uᶜ : Finset W) : Set W)).Preconnected) :=
    trimmed_minor (X := Uᶜ.filter fun x => s < (nbr H x ∩ U).card) hF hH h1 h2 hU
      (fun _ hx => ⟨mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩) ht big
  -- Mader's bound applies to the class and hence to all minors of B.
  let d := maderConst (s + 2 + n)
  have bound : DegreeBound F (2 * d) := degree_bound hF h1
  have pos : 1 ≤ d := Nat.one_le_of_lt (by unfold d maderConst; positivity)
  let D := 2 * d
  refine ⟨D + t * D ^ s, d, (fun V _ G A hG hA => ?_), pos, bound⟩
  obtain ⟨B, minor, sides, rows, free⟩ := trimmed V G A hG hA
  exact liu_wood_on_sides (D := D) (fun _ _ H hm =>
    bound _ H (hF _ _ _ _ hG (hm.trans minor))) free sides rows

/-- The vertex bound stated in Lemma 4.3. -/
theorem outside_vertices (hF : MinorClosed F)
    (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n))) (h2 : ¬ F _ (fanGraph s n)) :
    ∃ c' : ℕ, OutsideBound F s c' := by
  obtain ⟨c', _, outside, _⟩ := outside_density hF h1 h2
  exact ⟨c', outside⟩

end SimpleGraph.Contacts
