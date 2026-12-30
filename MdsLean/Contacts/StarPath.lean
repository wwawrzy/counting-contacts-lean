/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Arcs
import MdsLean.SimpleGraph.Minor.Defs
import MdsLean.SimpleGraph.RadiusDegreeBound
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Stars, paths and cliques

Three facts about finite graphs. A large connected graph contains a vertex
with many neighbours or a long path. If all its vertices are joined to s + 1
further vertices, this gives one of two minors, a complete bipartite graph or
the join of an independent set and a path. A graph in which every nonempty set
of vertices induces a subgraph with a vertex of small degree has few cliques.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V W C : Type*}

/-- An injective map that preserves edges gives a minor. -/
theorem minor_of_map {H : SimpleGraph W} {G : SimpleGraph V} {φ : W → V}
    (hφ : Function.Injective φ) (h : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) : H.IsMinor G := by
  refine ⟨⟨fun a => {φ a}, fun a => ⟨φ a, rfl⟩, ?_, ?_, ?_⟩⟩
  · intro a b hne
    exact Set.disjoint_singleton.mpr fun e => hne (hφ e)
  · intro a
    have : Nonempty ({φ a} : Set V) := ⟨⟨φ a, rfl⟩⟩
    exact Connected.of_subsingleton
  · exact fun a b e => ⟨φ a, rfl, φ b, rfl, h a b e⟩

/-- A connected graph with more than m ^ m vertices contains a vertex with at
least m neighbours or a path on m vertices. -/
theorem star_or_path [Fintype W] {J : SimpleGraph W} (hJ : J.Preconnected) {m : ℕ}
    (h : m ^ m < Fintype.card W) :
    (∃ z, m ≤ (nbr J z).card) ∨
      ∃ p : Fin m → W, Function.Injective p ∧
        ∀ i j : Fin m, i.val + 1 = j.val → J.Adj (p i) (p j) := by
  by_contra hn
  rw [not_or, not_exists] at hn
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨o⟩ : Nonempty W := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt h)
  -- every distance from o is smaller than m - 1
  have hd (v : W) : J.dist o v + 1 < m := by
    by_contra hv
    obtain ⟨p, hp, hl⟩ := (hJ o v).exists_path_of_dist
    refine h2 ⟨fun i => p.getVert i.val, ?_, ?_⟩
    · intro i j e
      refine Fin.ext (hp.getVert_injOn ?_ ?_ e)
      · have := i.isLt; simp only [Set.mem_setOf_eq]; omega
      · have := j.isLt; simp only [Set.mem_setOf_eq]; omega
    · intro i j e
      have := j.isLt
      have h3 := p.adj_getVert_succ (i := i.val) (by omega)
      rwa [e] at h3
  have hm : J.maxDegree ≤ m - 1 := by
    refine J.maxDegree_le_of_forall_degree_le _ fun v => ?_
    have := h1 v
    rw [card_nbr] at this
    omega
  have hs : Fintype.card W = ∑ i ∈ range (m - 1), (J.distanceSphere o i).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun v => J.dist o v) (t := range (m - 1))]
    · exact sum_congr rfl fun i _ => congrArg card (by ext v; simp)
    · intro v _
      have := hd v
      simp only [coe_range, Set.mem_Iio]
      omega
  have hle : ∑ i ∈ range (m - 1), (J.distanceSphere o i).card ≤ (m - 1) * m ^ (m - 1) := by
    refine (sum_le_card_nsmul _ _ (m ^ (m - 1)) fun i hi => ?_).trans (by simp)
    have hi := mem_range.mp hi
    exact (distanceSphere_card_le_pow hJ hm o i).trans ((Nat.pow_le_pow_left (by omega) i).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h0 := hd o
  have : (m - 1) * m ^ (m - 1) ≤ m ^ m := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_succ j)
  omega

/-- The join of two graphs. All edges between them are added. -/
def joined (A : SimpleGraph V) (B : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl a, .inl b => A.Adj a b
    | .inr a, .inr b => B.Adj a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := by
    rintro (a | a) (b | b) h
    exacts [A.symm h, trivial, trivial, B.symm h]
  loopless := ⟨by
    rintro (a | a) h
    exacts [A.irrefl h, B.irrefl h]⟩

/-- An independent set of s + 1 vertices joined to a path on n vertices. -/
def fanGraph (s n : ℕ) : SimpleGraph (Fin (s + 1) ⊕ Fin n) := joined ⊥ (pathGraph n)

/-- A vertex with n neighbours, all of them joined to s + 1 vertices. -/
theorem star_minor [Fintype W] {J : SimpleGraph W} {s n : ℕ} {z : W} (h : n ≤ (nbr J z).card) :
    (completeBipartiteGraph (Fin (s + 2)) (Fin n)).IsMinor
      (joined (⊥ : SimpleGraph (Fin (s + 1))) J) := by
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq h
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc])).symm
  have he (j : Fin n) : J.Adj z (e j).val := mem_nbr.mp (hU (e j).property)
  let φ : Fin (s + 2) ⊕ Fin n → Fin (s + 1) ⊕ W
    | .inl i => if h : i.val < s + 1 then .inl ⟨i.val, h⟩ else .inr z
    | .inr j => .inr (e j).val
  refine minor_of_map (φ := φ) ?_ ?_
  · rintro (i | i) (j | j) hij
    · have hi := i.isLt
      have hj := j.isLt
      by_cases h1 : i.val < s + 1 <;> by_cases h2 : j.val < s + 1 <;>
        simp only [φ, h1, h2, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq, Sum.inl.injEq,
          Fin.mk.injEq] at hij
      · exact congrArg _ (Fin.ext hij)
      · exact congrArg _ (Fin.ext (by omega))
    · by_cases h1 : i.val < s + 1 <;>
        simp only [φ, h1, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq, Sum.inr.injEq] at hij
      exact ((he j).ne hij).elim
    · by_cases h1 : j.val < s + 1 <;>
        simp only [φ, h1, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq, Sum.inr.injEq] at hij
      exact ((he i).ne hij.symm).elim
    · exact congrArg _ (e.injective (Subtype.ext (Sum.inr.inj hij)))
  · have key (i : Fin (s + 2)) (j : Fin n) :
        (joined (⊥ : SimpleGraph (Fin (s + 1))) J).Adj (φ (.inl i)) (φ (.inr j)) := by
      by_cases h1 : i.val < s + 1
      · simp only [φ, h1, dif_pos]; trivial
      · simp only [φ, h1, dif_neg, not_false_eq_true]; exact he j
    rintro (i | i) (j | j) hij
    · simp at hij
    · exact key i j
    · exact (key j i).symm
    · simp at hij

/-- A path on n vertices, all of them joined to s + 1 vertices. -/
theorem fan_minor {J : SimpleGraph W} {s n : ℕ} {p : Fin n → W}
    (hp : Function.Injective p) (h : ∀ i j : Fin n, i.val + 1 = j.val → J.Adj (p i) (p j)) :
    (fanGraph s n).IsMinor (joined (⊥ : SimpleGraph (Fin (s + 1))) J) := by
  refine minor_of_map (φ := Sum.map id p) (Function.injective_id.sumMap hp) ?_
  rintro (i | i) (j | j) hij
  · exact hij.elim
  · trivial
  · trivial
  · rcases pathGraph_adj.mp (show (pathGraph n).Adj i j from hij) with e | e
    · exact h i j e
    · exact (h j i e).symm

/-- The sets of j pairwise adjacent vertices in U. -/
def cliques (H : SimpleGraph C) (U : Finset C) (j : ℕ) : Finset (Finset C) :=
  (U.powersetCard j).filter fun K => ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b

theorem mem_cliques {H : SimpleGraph C} {U K : Finset C} {j : ℕ} :
    K ∈ cliques H U j ↔ K ⊆ U ∧ K.card = j ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b := by
  simp only [cliques, mem_filter, mem_powersetCard, and_assoc]

/-- If every nonempty subset of U has a vertex with at most D neighbours in
the subset, then U contains at most D ^ j cliques with j + 1 vertices for
each of its vertices. -/
theorem cliques_card (H : SimpleGraph C) {D : ℕ} (j : ℕ) (U : Finset C)
    (h : ∀ W ⊆ U, W.Nonempty → ∃ v ∈ W, (withinSet H W v).card ≤ D) :
    (cliques H U (j + 1)).card ≤ D ^ j * U.card := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · have : cliques H (∅ : Finset C) (j + 1) = ∅ := by
        refine eq_empty_of_forall_notMem fun K hK => ?_
        obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_filter.mp hK).1
        rw [subset_empty.mp h1] at h2
        simp at h2
      rw [this]
      simp
    obtain ⟨v, hv, hd⟩ := h U subset_rfl hU
    have h1 := ih (U.erase v) (erase_ssubset hv) fun W hW => h W (hW.trans (erase_subset _ _))
    have sub : cliques H U (j + 1) ⊆ cliques H (U.erase v) (j + 1) ∪
        ((withinSet H U v).powersetCard j).image (insert v) := by
      intro K hK
      obtain ⟨hK, hc⟩ := mem_filter.mp hK
      obtain ⟨hKU, hcard⟩ := mem_powersetCard.mp hK
      by_cases hvK : v ∈ K
      · refine mem_union_right _ (mem_image.mpr ⟨K.erase v, mem_powersetCard.mpr ⟨?_, ?_⟩,
          insert_erase hvK⟩)
        · intro a ha
          obtain ⟨hne, ha⟩ := mem_erase.mp ha
          exact mem_within.mpr ⟨hKU ha, hc v hvK a ha hne.symm⟩
        · rw [card_erase_of_mem hvK, hcard, Nat.add_sub_cancel]
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨fun a ha => mem_erase.mpr ⟨fun e => hvK (e ▸ ha), hKU ha⟩, hcard⟩, hc⟩)
    have h2 : (((withinSet H U v).powersetCard j).image (insert v)).card ≤ D ^ j := by
      refine card_image_le.trans ?_
      rw [card_powersetCard]
      exact (Nat.choose_le_choose j hd).trans (Nat.choose_le_pow D j)
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_union_le _ _
      _ ≤ D ^ j * (U.erase v).card + D ^ j := Nat.add_le_add h1 h2
      _ = D ^ j * U.card := by rw [← card_erase_add_one hv]; ring

end SimpleGraph.Contacts
