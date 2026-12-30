/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.SimpleGraph.Minor.Defs
import MdsLean.SimpleGraph.AverageDegree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Average degree forces complete minor (Diestel, Proposition 7.2.3)

If the average degree d(G) = 2|E|/|V| >= 2^(h-2), then G contains K_h as a minor.
This is a classical result connecting edge density to the existence of complete minors.

## Proof structure

The proof uses induction on h:
* **Base case (h = 2)**: d(G) ≥ 1 implies G has at least one edge, hence a K₂ minor.
* **Inductive step (h ≥ 3)**: If d(G) ≥ 2^(h-2), there exists a vertex v of degree
  ≥ 2^(h-2). The neighborhood N(v) induces a subgraph with average degree ≥ 2^(h-3).
  By IH, N(v) contains a K_{h-1} minor. Adding v extends this to a K_h minor.
  The minor model extension (Step 4) is fully proved. The neighborhood density
  argument (Step 2) is proved from a per-vertex common-neighbors hypothesis.

## References

* Diestel, *Graph Theory*, 5th ed., Proposition 7.2.3
* Kostochka (1984), Thomason (1984)
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Helper: extracting an edge from a non-empty graph -/

/-- A non-bottom graph has at least one edge. -/
private lemma exists_adj_of_ne_bot (G : SimpleGraph V)
    (hne : G ≠ ⊥) : ∃ v w : V, G.Adj v w := by
  by_contra h; push Not at h; apply hne; ext v w
  exact ⟨fun ha => absurd ha (h v w), fun hb => absurd hb (by simp [bot_adj])⟩

/-! ### K₂ minor model from an edge -/

/-- Given an edge {v, w} in G, construct a minor model of K₂ in G.
Branch set 0 = {v}, branch set 1 = {w}. -/
noncomputable def MinorModel.ofEdge (G : SimpleGraph V) {v w : V} (hadj : G.Adj v w) :
    MinorModel (SimpleGraph.completeGraph (Fin 2)) G where
  branchSet := fun i => if i = 0 then {v} else {w}
  nonempty := by intro i; fin_cases i <;> simp
  disjoint := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · exact fun heq => G.irrefl (heq ▸ hadj)
    · exact fun heq => G.irrefl (heq ▸ hadj.symm)
  connected := by intro i; fin_cases i <;> simp
  adjacent := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exfalso; revert hij; decide
    · exact ⟨v, Set.mem_singleton v, w, Set.mem_singleton w, hadj⟩
    · exact ⟨w, Set.mem_singleton w, v, Set.mem_singleton v, hadj.symm⟩
    · exfalso; revert hij; decide

/-! ### Helper lemmas for the inductive step -/

/-- **Step 1 of the inductive step**: If `c * |V| ≤ 2|E|` and `|V| > 0`,
then `G.maxDegree ≥ c`. This follows from `2|E| ≤ maxDegree * |V|`. -/
private lemma maxDegree_ge_of_avg_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) (hV : 0 < Fintype.card V)
    (havg : c * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    c ≤ G.maxDegree := by
  have h2 := G.two_mul_card_edges_le_maxDegree_mul_card
  have hle : c * Fintype.card V ≤ G.maxDegree * Fintype.card V := by linarith
  exact Nat.le_of_mul_le_mul_right hle hV

/-- **Step 1b**: There exists a vertex achieving the maximum degree. Combined with
`maxDegree_ge_of_avg_bound`, we get a vertex of degree ≥ c. -/
private lemma exists_vertex_high_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) (hV : 0 < Fintype.card V)
    (havg : c * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ v : V, c ≤ G.degree v := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, by linarith [maxDegree_ge_of_avg_bound G c hV havg]⟩

/-- **Step 4**: Extending a K_{h-1} minor model in the neighborhood to a K_h minor model.

If `v` is a vertex of `G`, and `G.induce (G.neighborSet v)` contains `K_{h-1}` as a minor,
then `G` contains `K_h` as a minor. The new branch set for the additional vertex of `K_h`
is `{v}`, and it connects to all existing branch sets because each branch set lies
within `N(v)` and `v` is adjacent to everything in `N(v)`.

**Fully proved.** The proof constructs Fin h → Set V branch sets by combining the
K_{h-1} minor model (on Fin (h-1) mapped into N(v) ⊂ V) with the singleton {v}.
Branch set 0 = {v}, branch set (i+1) = Subtype.val '' (m.branchSet i).
Key ingredients: Fin index arithmetic, connectivity transfer via graph homomorphism,
disjointness from irreflexivity (v ∉ N(v)) and original branch set disjointness. -/
private lemma extend_minor_from_neighborhood (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (h : ℕ) (hh : 3 ≤ h)
    (hminor : ¬ (G.induce (G.neighborSet v)).IsKMinorFree (h - 1)) :
    ¬ G.IsKMinorFree h := by
  -- Helper: connectivity transfers through Subtype.val image
  have image_connected : ∀ (S : Set V) (T : Set S) (hconn : (G.induce S).induce T |>.Connected),
      (G.induce (Subtype.val '' T)).Connected := by
    intro S T hconn
    rw [connected_iff_exists_forall_reachable] at hconn ⊢
    obtain ⟨⟨root, hroot⟩, hreach⟩ := hconn
    refine ⟨⟨root.val, Set.mem_image_of_mem _ hroot⟩, ?_⟩
    intro ⟨w, hw⟩
    obtain ⟨⟨w', hw'_S⟩, hw'_T, hw'_eq⟩ := hw
    subst hw'_eq
    specialize hreach ⟨⟨w', hw'_S⟩, hw'_T⟩
    -- Transfer the walk via Reachable.map
    obtain ⟨walk⟩ := hreach
    constructor
    -- Define the homomorphism explicitly as a `let` so it's transparent
    let hom : ((G.induce S).induce T) →g (G.induce (Subtype.val '' T)) :=
      ⟨fun ⟨⟨u, hu_S⟩, hu_T⟩ => ⟨u, Set.mem_image_of_mem _ hu_T⟩,
       fun {a b} hadj => hadj⟩
    exact walk.map hom
  -- Extract the minor model
  have ⟨m⟩ : (completeGraph (Fin (h - 1))) ≤m (G.induce (G.neighborSet v)) := by
    by_contra h_contra; exact hminor (fun ⟨mm⟩ => h_contra ⟨mm⟩)
  -- Build a K_h minor model in G
  intro hfree; apply hfree
  -- For i : Fin h, branch set is: {v} if i=0, else Subtype.val '' m.branchSet (i-1)
  -- Helper: lift index from Fin h (with i.val > 0) to Fin (h-1)
  -- Using `let` so that it's definitionally transparent
  let idx : ∀ i : Fin h, i.val ≠ 0 → Fin (h - 1) :=
    fun i hi => ⟨i.val - 1, by omega⟩
  -- Helper: elements of branch sets are in G.neighborSet v
  have mem_nbr : ∀ (i : Fin (h - 1)) (w : G.neighborSet v),
      w ∈ m.branchSet i → (w : V) ∈ G.neighborSet v := fun _ w _ => w.prop
  -- The branch sets
  let bs : Fin h → Set V := fun i =>
    if hi : i.val = 0 then {v}
    else Subtype.val '' (m.branchSet (idx i hi))
  refine ⟨{ branchSet := bs, nonempty := ?_, disjoint := ?_,
             connected := ?_, adjacent := ?_ }⟩
  · -- Nonempty
    intro i; dsimp only [bs]
    split
    · exact ⟨v, rfl⟩
    · rename_i hi
      obtain ⟨w, hw⟩ := m.nonempty (idx i hi)
      exact ⟨w.val, Set.mem_image_of_mem _ hw⟩
  · -- Disjoint
    intro i j hij
    simp only [bs]
    rw [Set.disjoint_left]
    intro u hui huj
    split at hui <;> split at huj
    case isTrue.isTrue hi hj =>
      exact hij (Fin.ext (by omega))
    case isTrue.isFalse hi hj =>
      rw [Set.mem_singleton_iff] at hui
      obtain ⟨⟨w, hw_nbr⟩, _, hw_eq⟩ := huj
      -- w ∈ G.neighborSet v and w = u = v, giving G.Adj v v
      simp only [Subtype.coe_mk] at hw_eq
      rw [hui] at hw_eq
      rw [hw_eq] at hw_nbr
      exact G.irrefl hw_nbr
    case isFalse.isTrue hi hj =>
      rw [Set.mem_singleton_iff] at huj
      obtain ⟨⟨w, hw_nbr⟩, _, hw_eq⟩ := hui
      simp only [Subtype.coe_mk] at hw_eq
      rw [huj] at hw_eq
      rw [hw_eq] at hw_nbr
      exact G.irrefl hw_nbr
    case isFalse.isFalse hi hj =>
      obtain ⟨⟨wi, hwi_nbr⟩, hwi_bs, rfl⟩ := hui
      obtain ⟨⟨wj, hwj_nbr⟩, hwj_bs, hwij⟩ := huj
      -- hwij : wj = wi (as V-elements), so the subtypes are equal
      have hsub : (⟨wj, hwj_nbr⟩ : G.neighborSet v) = ⟨wi, hwi_nbr⟩ :=
        Subtype.ext hwij
      rw [hsub] at hwj_bs
      -- Now hwi_bs and hwj_bs place ⟨wi, hwi_nbr⟩ in both branch sets
      have hne : idx i hi ≠ idx j hj := by
        intro heq; apply hij
        have := congr_arg Fin.val heq
        simp only [idx] at this
        exact Fin.ext (by omega)
      exact (m.disjoint _ _ hne).ne_of_mem hwi_bs hwj_bs rfl
  · -- Connected
    intro i; dsimp only [bs]
    by_cases hi : i.val = 0
    · rw [dif_pos hi]
      haveI : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
      haveI : Subsingleton ({v} : Set V) := Unique.instSubsingleton
      exact Connected.of_subsingleton
    · rw [dif_neg hi]
      exact image_connected (G.neighborSet v) (m.branchSet (idx i hi)) (m.connected (idx i hi))
  · -- Adjacent
    intro i j hadj_kh
    dsimp only [bs]
    have hij : i ≠ j := hadj_kh.ne
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      <;> simp only [hi, hj, dite_true, dite_false]
    · exact absurd (Fin.ext (by omega)) hij
    · -- i=0 maps to {v}, j>0 maps to image of branch set ⊂ N(v)
      obtain ⟨w, hw⟩ := m.nonempty (idx j hj)
      -- w : G.neighborSet v, so w.prop : G.Adj v w.val  (since neighborSet v = {u | G.Adj v u})
      exact ⟨v, rfl, w.val, Set.mem_image_of_mem _ hw, w.prop⟩
    · -- symmetric
      obtain ⟨w, hw⟩ := m.nonempty (idx i hi)
      exact ⟨w.val, Set.mem_image_of_mem _ hw, v, rfl, w.prop.symm⟩
    · -- Both > 0: use adjacency from m
      have hadj' : (completeGraph (Fin (h - 1))).Adj (idx i hi) (idx j hj) := by
        simp only [completeGraph, ne_eq]
        intro heq; apply hij
        have := congr_arg Fin.val heq
        simp only [idx] at this
        exact Fin.ext (by omega)
      obtain ⟨w₁, hw₁, w₂, hw₂, hadj_ind⟩ := m.adjacent _ _ hadj'
      exact ⟨w₁.val, Set.mem_image_of_mem _ hw₁,
             w₂.val, Set.mem_image_of_mem _ hw₂, hadj_ind⟩

/-! ### Neighborhood density helpers -/

/-- An induced subgraph `G.induce s` is a minor of `G`. The branch sets are singletons. -/
private theorem induce_isMinor_local (G : SimpleGraph V)
    (s : Set V) : (G.induce s) ≤m G := by
  constructor
  refine {
    branchSet := fun v => {v.val}
    nonempty := fun v => Set.singleton_nonempty v.val
    disjoint := fun v1 v2 hne => by
      simp only [Set.disjoint_singleton]
      exact fun h => hne (Subtype.val_injective h)
    connected := fun v => ?_
    adjacent := fun v1 v2 hadj =>
      ⟨v1.val, rfl, v2.val, rfl, hadj⟩
  }
  haveI : Nonempty ({v.val} : Set V) := (Set.singleton_nonempty v.val).to_subtype
  haveI : Subsingleton ({v.val} : Set V) := Unique.instSubsingleton
  exact Connected.of_subsingleton

/-- Removing a vertex of degree < t from a graph with avg degree ≥ 2t preserves
the average degree condition. -/
private lemma remove_low_degree_preserves_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (v : V) (hv : G.degree v < t)
    (havg : 2 * t * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    2 * t * Fintype.card ({v}ᶜ : Set V) ≤
      2 * (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
  rw [Fintype.card_compl_set, Set.card_singleton]
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  have hle : G.degree v ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset v
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  zify [hle, hV] at *; nlinarith

/-- Auxiliary for `avg_degree_implies_min_degree`: induction on the card bound `n`.
The statement is universe-polymorphic in V' so the recursive call (on a subtype)
can instantiate V' to a different type. -/
private theorem avg_degree_implies_min_degree_aux :
    ∀ (n : ℕ) (t : ℕ)
    (V' : Type u_1) [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj],
    Fintype.card V' ≤ n →
    0 < Fintype.card V' →
    2 * t * Fintype.card V' ≤ 2 * G'.edgeFinset.card →
    ∃ (V'' : Type u_1) (_ : Fintype V'') (_ : DecidableEq V'')
      (G'' : SimpleGraph V'') (_ : DecidableRel G''.Adj),
      0 < Fintype.card V'' ∧
      (∀ w : V'', t ≤ G''.degree w) ∧
      (2 * t * Fintype.card V'' ≤ 2 * G''.edgeFinset.card) ∧
      (∀ h : ℕ, G'.IsKMinorFree h → G''.IsKMinorFree h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t V' _ _ G' _ hn hV' havg
  by_cases hmin : ∀ w : V', t ≤ G'.degree w
  · exact ⟨V', inferInstance, inferInstance, G', inferInstance, hV', hmin, havg,
      fun _ hf => hf⟩
  · push_neg at hmin
    obtain ⟨v₀, hv₀⟩ := hmin
    -- |V'| ≥ 2 (if |V'| = 1, then t > deg ≥ 0 forces t ≥ 1, but 2t ≤ 2|E| and |E| = 0 for 1 vertex)
    have hV'_ge2 : 2 ≤ Fintype.card V' := by
      by_contra hlt; push_neg at hlt
      have hle1 : Fintype.card V' ≤ 1 := by omega
      have hcard1 : Fintype.card V' = 1 := by omega
      have hd : G'.degree v₀ = 0 := by have := G'.degree_lt_card_verts v₀; omega
      have hedge0 : G'.edgeFinset.card = 0 := by
        have hhs := G'.sum_degrees_eq_twice_card_edges
        have huniq : ∀ w : V', w = v₀ :=
          fun w => Fintype.card_le_one_iff.mp hle1 w v₀
        have hsum1 : (Finset.univ : Finset V').sum (fun v => G'.degree v) = G'.degree v₀ := by
          conv_lhs => rw [show (Finset.univ : Finset V') = {v₀} from by
            ext w; simp [huniq w]]
          simp
        omega
      -- Now: 2*t*1 ≤ 2*0, so t = 0, but G'.degree v₀ = 0 ≥ t = 0, contradiction
      have ht0 : t = 0 := by rw [hcard1] at havg; omega
      exact absurd (ht0 ▸ Nat.zero_le (G'.degree v₀)) (not_le.mpr hv₀)
    have hcard_compl_pos : 0 < Fintype.card ({v₀}ᶜ : Set V') := by
      rw [Fintype.card_compl_set, Set.card_singleton]; omega
    have hcard_compl_lt : Fintype.card ({v₀}ᶜ : Set V') < n := by
      rw [Fintype.card_compl_set, Set.card_singleton]; omega
    have havg' := remove_low_degree_preserves_avg G' t v₀ hv₀ havg
    obtain ⟨V'', _, _, G'', _, hV'', hmin'', havg'', htrans''⟩ :=
      ih _ hcard_compl_lt t ({v₀}ᶜ : Set V') (G'.induce ({v₀}ᶜ : Set V'))
        (le_refl _) hcard_compl_pos havg'
    exact ⟨V'', inferInstance, inferInstance, G'', inferInstance, hV'', hmin'', havg'',
      fun h hfree => htrans'' h (IsHMinorFree.minor hfree (induce_isMinor_local G' _))⟩

/-- **Helper (degeneracy argument)**: Every graph with average degree ≥ 2t has a
subgraph with minimum degree ≥ t.

This is a classical result (Diestel, Proposition 1.2.2): repeatedly remove vertices
of degree < t. Each removal preserves the avg degree condition. The process
terminates because |V| decreases.

The transfer condition: if G is K_h-minor-free, then G' is too (because G' ≤m G
via `induce_isMinor_local` and minor-freeness is inherited by subgraphs). -/
lemma avg_degree_implies_min_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (hV : 0 < Fintype.card V)
    (havg : 2 * t * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ (V' : Type u_1) (_ : Fintype V') (_ : DecidableEq V')
      (G' : SimpleGraph V') (_ : DecidableRel G'.Adj),
      0 < Fintype.card V' ∧
      (∀ v : V', t ≤ G'.degree v) ∧
      (2 * t * Fintype.card V' ≤ 2 * G'.edgeFinset.card) ∧
      (∀ h : ℕ, G.IsKMinorFree h → G'.IsKMinorFree h) :=
  avg_degree_implies_min_degree_aux (Fintype.card V) t V G (le_refl _) hV havg

/-- The degree of w in G[N(v)] equals the number of common neighbors of v and w.
This is a key identity connecting induced subgraph degree to common neighborhoods. -/
private lemma induce_neighborSet_degree_eq_card_commonNeighbors
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (w : G.neighborSet v) :
    (G.induce (G.neighborSet v)).degree w = Fintype.card (G.commonNeighbors v w) := by
  rw [← card_neighborSet_eq_degree]
  apply Fintype.card_of_bijective
    (f := fun (x : (G.induce (G.neighborSet v)).neighborSet w) =>
      (⟨x.val.val, by
        have hx := x.prop
        simp only [mem_neighborSet] at hx
        rw [mem_commonNeighbors]
        exact ⟨x.val.prop, hx⟩
      ⟩ : G.commonNeighbors v ↑w))
  refine ⟨fun a b heq => ?_, fun ⟨u, hu⟩ => ?_⟩
  · simp only [Subtype.mk.injEq] at heq
    exact Subtype.ext (Subtype.ext heq)
  · rw [mem_commonNeighbors] at hu
    exact ⟨⟨⟨u, hu.1⟩, by
      simp only [mem_neighborSet, comap_adj, Function.Embedding.subtype_apply]
      exact hu.2⟩, by simp⟩

/-- **Helper (common neighbors → induced degree)**: If v and w are adjacent and they
have at least t common neighbors, then w has degree ≥ t in G[N(v)].

This replaces the original `neighborhood_min_degree_bound` which was FALSE as stated.
The correct version uses the common-neighbors hypothesis directly. -/
lemma commonNeighbors_implies_induced_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (t : ℕ)
    (w : G.neighborSet v)
    (hcn : t ≤ Fintype.card (G.commonNeighbors v w)) :
    t ≤ (G.induce (G.neighborSet v)).degree w := by
  rw [induce_neighborSet_degree_eq_card_commonNeighbors]
  exact hcn

/-- **Step 2 (neighborhood density)**: If v has degree >= 2^(h-2) and h >= 3,
and every vertex in N(v) has degree >= 2^(h-1-2) in the induced subgraph G[N(v)]
(the `hmin_induced` hypothesis), then G[N(v)] satisfies the average degree
condition for K_{h-1}, i.e., `2^(h-1-2) * |N(v)| <= 2 * |E(G[N(v)])|`.

The previous version (without `hmin_induced`) was **FALSE** -- a star K_{1,n}
is a counterexample. The added hypothesis is provable from Diestel's proof
structure: first extract a minimal dense subgraph (via `avg_degree_implies_min_degree`),
then use `neighborhood_min_degree_bound` to get the per-vertex lower bound.

**Proof**: By handshaking (`sum_degrees_eq_twice_card_edges`), we have
`sum_{w in N(v)} deg_{G[N(v)]}(w) = 2|E(G[N(v)])|`. The hypothesis `hmin_induced`
gives each summand >= 2^(h-1-2), so `|N(v)| * 2^(h-1-2) <= sum = 2|E|`.
Fully proved using `Finset.card_nsmul_le_sum`. -/
private lemma neighborhood_density (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (h : ℕ) (hh3 : 3 ≤ h)
    (hdeg : 2 ^ (h - 2) ≤ G.degree v)
    (hmin_induced : ∀ w : G.neighborSet v,
      2 ^ (h - 1 - 2) ≤ (G.induce (G.neighborSet v)).degree w) :
    let Nv := G.neighborSet v
    2 ^ (h - 1 - 2) * Fintype.card Nv ≤
      2 * (G.induce Nv).edgeFinset.card := by
  intro Nv
  -- Handshaking: sum of degrees = 2|E|
  have hshake := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce Nv)
  -- Lower bound on sum using hmin_induced
  have hsum : (Finset.univ : Finset Nv).card • (2 ^ (h - 1 - 2)) ≤
      (Finset.univ : Finset Nv).sum (fun w => (G.induce Nv).degree w) := by
    apply Finset.card_nsmul_le_sum
    intro w _
    exact hmin_induced w
  rw [hshake, Finset.card_univ] at hsum
  -- hsum : Fintype.card Nv • 2^(h-1-2) ≤ 2 * edgeFinset.card
  -- goal : 2^(h-1-2) * Fintype.card Nv ≤ 2 * edgeFinset.card
  -- nsmul on Nat is just mul, and we need commutativity
  rw [smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- **Step 2b (neighborhood nonempty)**: If v has degree ≥ 2^(h-2) and h ≥ 3,
then v has at least one neighbor (N(v) is nonempty). -/
private lemma neighborhood_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (h : ℕ) (hh3 : 3 ≤ h)
    (hdeg : 2 ^ (h - 2) ≤ G.degree v) :
    0 < Fintype.card (G.neighborSet v) := by
  rw [G.card_neighborSet_eq_degree]
  exact lt_of_lt_of_le (by positivity) hdeg

/-! ### Edge contraction infrastructure (Diestel §7.2)

Edge contraction is the key operation needed for the common-neighbours bound:
in a ε-minimal minor, contracting any edge {s,t} produces a minor with
|E| - 1 - |CN(s,t)| edges, and by minimality this forces |CN(s,t)| ≥ k. -/

/-- **Edge contraction**: contract edge `{s, t}` by merging `s` into `t`.
The result lives on vertex type `({s}ᶜ : Set V)`: vertex `t` inherits the
union `N(s) ∪ N(t)` of neighbourhoods, all other adjacencies are unchanged,
and vertex `s` is deleted. -/
noncomputable def contractAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (hadj : G.Adj s t) : SimpleGraph ({s}ᶜ : Set V) where
  Adj v w :=
    v ≠ w ∧
    ((v.val = t ∧ (G.Adj t w.val ∨ G.Adj s w.val)) ∨
     (w.val = t ∧ (G.Adj v.val t ∨ G.Adj v.val s)) ∨
     (v.val ≠ t ∧ w.val ≠ t ∧ G.Adj v.val w.val))
  symm v w := by
    intro ⟨hne, h⟩; refine ⟨hne.symm, ?_⟩
    rcases h with ⟨rfl, hor⟩ | ⟨rfl, hor⟩ | ⟨hv, hw, ha⟩
    · exact Or.inr (Or.inl ⟨rfl, hor.imp G.adj_symm G.adj_symm⟩)
    · exact Or.inl ⟨rfl, hor.imp G.adj_symm G.adj_symm⟩
    · exact Or.inr (Or.inr ⟨hw, hv, ha.symm⟩)
  loopless := ⟨fun v ⟨h, _⟩ => h rfl⟩

/-- `contractAdj` has decidable adjacency. -/
noncomputable instance contractAdj_decidableRel (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (hadj : G.Adj s t) :
    DecidableRel (G.contractAdj s t hadj).Adj := by
  intro v w; unfold contractAdj; exact inferInstance

/-- **Edge contraction is a minor**: `G.contractAdj s t hadj` is a minor of `G`.

Branch sets: `{s, t}` for vertex `t` (the merged vertex), `{v}` for other `v ≠ s`.
Connected: `{s,t}` is connected via the edge `G.Adj s t`.
Adjacent: follows from the definition of `contractAdj`. -/
-- Helper: branch sets for the contraction minor model
private def contractBranchSet (s t : V) (v : ({s}ᶜ : Set V)) : Set V :=
  if v.val = t then {s, t} else {v.val}

private theorem contractAdj_isMinor (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (hadj : G.Adj s t) :
    (G.contractAdj s t hadj) ≤m G := by
  have hne : s ≠ t := hadj.ne
  refine ⟨{
    branchSet := contractBranchSet s t
    nonempty := fun v => by
      unfold contractBranchSet
      split
      · exact ⟨s, Set.mem_insert s _⟩
      · exact ⟨v.val, rfl⟩
    disjoint := fun v₁ v₂ hne₁₂ => by
      unfold contractBranchSet
      rw [Set.disjoint_iff]; intro u ⟨hu₁, hu₂⟩
      split_ifs at hu₁ hu₂ with h₁ h₂ h₂
      · exact (hne₁₂ (Subtype.ext (h₁.trans h₂.symm))).elim
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁
        simp only [Set.mem_singleton_iff] at hu₂
        rcases hu₁ with rfl | rfl <;> [exact v₂.prop hu₂.symm; exact h₂ hu₂.symm]
      · simp only [Set.mem_singleton_iff] at hu₁
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₂
        rcases hu₂ with rfl | rfl <;> [exact v₁.prop hu₁.symm; exact h₁ hu₁.symm]
      · simp only [Set.mem_singleton_iff] at hu₁ hu₂
        exact (hne₁₂ (Subtype.ext (hu₁.symm.trans hu₂))).elim
    connected := fun v => by
      unfold contractBranchSet
      by_cases hvt : v.val = t
      · rw [if_pos hvt, connected_iff_exists_forall_reachable]
        refine ⟨⟨s, Set.mem_insert s _⟩, fun ⟨w, hw⟩ => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact Reachable.refl _
        · refine ⟨Walk.cons ?_ Walk.nil⟩
          exact hadj
      · rw [if_neg hvt]
        haveI : Nonempty ({v.val} : Set V) := ⟨⟨v.val, rfl⟩⟩
        haveI : Subsingleton ({v.val} : Set V) := Set.subsingleton_singleton.coe_sort
        exact Connected.of_subsingleton
    adjacent := fun v₁ v₂ ha => by
      unfold contractBranchSet
      obtain ⟨hne₁₂, h_adj⟩ := ha
      rcases h_adj with ⟨h₁, hor⟩ | ⟨h₂, hor⟩ | ⟨hne₁, hne₂, hadj'⟩
      · -- v₁.val = t
        have hv₂ne : v₂.val ≠ t := fun heq => hne₁₂ (Subtype.ext (h₁.trans heq.symm))
        simp only [h₁, ↓reduceIte, hv₂ne]
        rcases hor with hadj' | hadj'
        · exact ⟨t, Set.mem_insert_of_mem s rfl, v₂.val, rfl, hadj'⟩
        · exact ⟨s, Set.mem_insert s _, v₂.val, rfl, hadj'⟩
      · -- v₂.val = t
        have hv₁ne : v₁.val ≠ t := fun heq => hne₁₂ (Subtype.ext (heq.trans h₂.symm))
        simp only [hv₁ne, ↓reduceIte, h₂]
        rcases hor with hadj' | hadj'
        · exact ⟨v₁.val, rfl, t, Set.mem_insert_of_mem s rfl, hadj'⟩
        · exact ⟨v₁.val, rfl, s, Set.mem_insert s _, hadj'⟩
      · -- neither is t
        simp only [hne₁, ↓reduceIte, hne₂]
        exact ⟨v₁.val, rfl, v₂.val, rfl, hadj'⟩
  }⟩

/-- The vertex type of `contractAdj` has one fewer vertex than `V`. -/
private lemma card_contractAdj_vertices (s : V) :
    Fintype.card ({s}ᶜ : Set V) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set, Set.card_singleton]

/-- **Edge count for contraction**:
`|E(G/st)| + 1 + |CN(s,t)| = |E(G)|`.

Equivalently, `|E(G/st)| = |E(G)| - 1 - |CN(s,t)|`: the contraction removes
exactly the edge `{s,t}` and one copy of each edge `{s,u}` for `u ∈ CN(s,t)`. -/
private lemma card_edgeFinset_contractAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (hadj : G.Adj s t) (hne : s ≠ t) :
    (G.contractAdj s t hadj).edgeFinset.card + 1 +
      Fintype.card (G.commonNeighbors s t) = G.edgeFinset.card := by
  -- We partition G.edgeFinset into "dropped" edges and a bijective image of contractAdj edges.
  -- Dropped = {s(s,t)} ∪ {s(s,u) | u ∈ CN(s,t)}: the contracted edge + one copy per common nbr.
  set G' := G.contractAdj s t hadj with hG'_def
  set CN := (G.commonNeighbors s t).toFinset with hCN_def
  set cn_edges := CN.image (fun u => s(s, u)) with hcn_edges_def
  set dropped := ({s(s, t)} : Finset (Sym2 V)) ∪ cn_edges with hdropped_def
  -- Key facts about CN
  have hCN_card : CN.card = Fintype.card (G.commonNeighbors s t) := Set.toFinset_card _
  have hs_not_cn : s ∉ CN := by simp [CN, Set.mem_toFinset, mem_commonNeighbors]
  have ht_not_cn : t ∉ CN := by simp [CN, Set.mem_toFinset, mem_commonNeighbors]
  -- cn_edges injection: s(s, u₁) = s(s, u₂) → u₁ = u₂ for u_i ∈ CN (since u_i ≠ s)
  have hcn_inj : Set.InjOn (fun u => s(s, u)) ↑CN := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hu₁ (by simpa using hs_not_cn)
  have hcn_card : cn_edges.card = CN.card :=
    Finset.card_image_of_injOn hcn_inj
  -- Disjointness: s(s,t) ∉ cn_edges (because t ∉ CN)
  have hst_not_cn : s(s, t) ∉ cn_edges := by
    simp only [hcn_edges_def, Finset.mem_image]
    rintro ⟨u, hu, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hu ht_not_cn
    · exact absurd hu hs_not_cn
  have hdisj : Disjoint ({s(s, t)} : Finset (Sym2 V)) cn_edges := by
    rwa [Finset.disjoint_singleton_left]
  -- |dropped| = 1 + |CN|
  have hdropped_card : dropped.card = 1 + Fintype.card (G.commonNeighbors s t) := by
    rw [hdropped_def, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        hcn_card, hCN_card]
  -- dropped ⊆ G.edgeFinset
  have hdropped_sub : dropped ⊆ G.edgeFinset := by
    intro e he
    rw [hdropped_def, Finset.mem_union] at he
    rcases he with he | he
    · rw [Finset.mem_singleton.mp he, mem_edgeFinset, mem_edgeSet]
      exact hadj
    · rw [hcn_edges_def, Finset.mem_image] at he
      obtain ⟨u, hu, rfl⟩ := he
      rw [mem_edgeFinset, mem_edgeSet]
      rw [Set.mem_toFinset, mem_commonNeighbors] at hu
      exact hu.1
  -- The main step: build a bijection G.edgeFinset \ dropped ↔ G'.edgeFinset.
  -- Define σ : V → {s}ᶜ by σ(s) = t, σ(v) = v for v ≠ s; then φ = Sym2.map σ.
  have hts : t ∈ ({s}ᶜ : Set V) := Set.mem_compl (by simp [hne.symm])
  let σ : V → ({s}ᶜ : Set V) := fun v =>
    if h : v = s then ⟨t, hts⟩ else ⟨v, Set.mem_compl (by simp [h])⟩
  have hσ_val_s : (σ s).val = t := by simp [σ, dif_pos rfl]
  have hσ_val_ne : ∀ v, v ≠ s → (σ v).val = v := by
    intro v hv; simp [σ, dif_neg hv]
  let φ : Sym2 V → Sym2 ({s}ᶜ : Set V) := Sym2.map σ
  -- f = Subtype.val ∘ σ : V → V maps s↦t, v↦v
  -- Used to reduce Sym2.map σ equalities to V-level equalities
  have hf_s : (Subtype.val ∘ σ) s = t := hσ_val_s
  have hf_ne : ∀ v, v ≠ s → (Subtype.val ∘ σ) v = v := hσ_val_ne
  have hf_eq_cases : ∀ x y, (Subtype.val ∘ σ) x = (Subtype.val ∘ σ) y →
      x = y ∨ (x = s ∧ y = t) ∨ (x = t ∧ y = s) := by
    intro x y h
    by_cases hxs : x = s
    · rw [hxs, hf_s] at h
      by_cases hys : y = s
      · left; exact hxs.trans hys.symm
      · rw [hf_ne y hys] at h; right; left; exact ⟨hxs, h.symm⟩
    · rw [hf_ne x hxs] at h
      by_cases hys : y = s
      · rw [hys, hf_s] at h; right; right; exact ⟨h, hys⟩
      · rw [hf_ne y hys] at h; left; exact h
  -- The bijection via Finset.card_bij
  have hbij : (G.edgeFinset \ dropped).card = G'.edgeFinset.card := by
    apply Finset.card_bij (fun a _ => φ a)
    · -- maps_to: φ sends G.edgeFinset \ dropped into G'.edgeFinset
      intro a ha
      rw [Finset.mem_sdiff] at ha; obtain ⟨ha_mem, ha_not⟩ := ha
      rw [mem_edgeFinset] at ha_mem ⊢
      revert ha_mem ha_not
      refine Sym2.ind (fun v w ha_adj ha_not => ?_) a
      rw [mem_edgeSet] at ha_adj
      change Sym2.map σ s(v, w) ∈ G'.edgeSet
      rw [Sym2.map_pair_eq, mem_edgeSet, hG'_def]
      have hvw : v ≠ w := ha_adj.ne
      have hσ_ne_vw : σ v ≠ σ w := by
        intro heq
        have hval := congr_arg Subtype.val heq
        rcases hf_eq_cases v w hval with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw rfl
        · apply ha_not; rw [hdropped_def]
          exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
        · apply ha_not; rw [hdropped_def]
          exact Finset.mem_union_left _ (Finset.mem_singleton.mpr Sym2.eq_swap)
      refine ⟨hσ_ne_vw, ?_⟩
      by_cases hvs : v = s
      · -- v = s: σ v = ⟨t,...⟩
        have hws : w ≠ s := fun h => hvw (hvs.trans h.symm)
        left; constructor
        · show (σ v).val = t; rw [hvs]; exact hσ_val_s
        · right; show G.Adj s (σ w).val
          rw [hσ_val_ne w hws]; exact hvs ▸ ha_adj
      · by_cases hws : w = s
        · -- w = s: σ w = ⟨t,...⟩
          right; left; constructor
          · show (σ w).val = t; rw [hws]; exact hσ_val_s
          · right; show G.Adj (σ v).val s
            rw [hσ_val_ne v hvs]; exact hws ▸ ha_adj
        · -- Neither v nor w is s
          by_cases hvt : v = t
          · left; constructor
            · show (σ v).val = t; rw [hσ_val_ne v hvs]; exact hvt
            · left; show G.Adj t (σ w).val
              rw [hσ_val_ne w hws]; exact hvt ▸ ha_adj
          · by_cases hwt : w = t
            · right; left; constructor
              · show (σ w).val = t; rw [hσ_val_ne w hws]; exact hwt
              · left; show G.Adj (σ v).val t
                rw [hσ_val_ne v hvs]; exact hwt ▸ ha_adj
            · right; right
              exact ⟨by show (σ v).val ≠ t; rw [hσ_val_ne v hvs]; exact hvt,
                by show (σ w).val ≠ t; rw [hσ_val_ne w hws]; exact hwt,
                by show G.Adj (σ v).val (σ w).val
                   rw [hσ_val_ne v hvs, hσ_val_ne w hws]; exact ha_adj⟩
    · -- inj: φ is injective on G.edgeFinset \ dropped
      intro a₁ ha₁ a₂ ha₂ hφ_eq
      rw [Finset.mem_sdiff] at ha₁ ha₂
      by_contra hne_a
      -- Lift to V-level
      have hfval : Sym2.map (Subtype.val ∘ σ) a₁ = Sym2.map (Subtype.val ∘ σ) a₂ := by
        rw [← Sym2.map_map, ← Sym2.map_map]; exact congr_arg _ hφ_eq
      obtain ⟨v₁, w₁, rfl⟩ := Sym2.exists.mp ⟨a₁, rfl⟩
      obtain ⟨v₂, w₂, rfl⟩ := Sym2.exists.mp ⟨a₂, rfl⟩
      simp only [Sym2.map_pair_eq, Function.comp_apply] at hfval
      rw [Sym2.eq_iff] at hfval
      rw [mem_edgeFinset, mem_edgeSet] at ha₁ ha₂
      -- Helpers for dropped membership
      have hcn_drop : ∀ x y, x = s → G.Adj s y → G.Adj t y → s(x, y) ∈ dropped := by
        intro x y hx hs_y ht_y; rw [hx, hdropped_def]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,
          Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hs_y, ht_y⟩), rfl⟩)
      have hcn_drop' : ∀ x y, y = s → G.Adj s x → G.Adj t x → s(x, y) ∈ dropped := by
        intro x y hy hs_x ht_x; rw [hy, Sym2.eq_swap, hdropped_def]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,
          Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hs_x, ht_x⟩), rfl⟩)
      have hst_drop : ∀ x y, x = s → y = t → s(x, y) ∈ dropped := by
        intro x y hx hy; rw [hx, hy, hdropped_def]
        exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
      -- Process case analysis. For each pair equality from hf_eq_cases,
      -- either the endpoints match (giving a₁ = a₂, contradiction),
      -- or one is {s,t}, giving dropped membership (contradiction) or a loop.
      -- We use a uniform handler for the {s,t} collapse cases.
      -- Given hx : x₁ = s, hy : y₁ = t (or vice versa), and the adj hypotheses,
      -- derive contradiction.
      -- Helper to handle the case analysis uniformly
      -- For each pair of equalities from Sym2.eq_iff, we get 2 endpoint-pair equalities.
      -- From hf_eq_cases on each, the "x = y" case gives matching endpoints.
      -- The "{s,t}" cases give dropped/loop contradictions.
      -- Suffices: a uniform lemma that given matching f-images of two edge pairs,
      -- either the pairs are equal (as Sym2) or we get a contradiction.
      suffices hsuff : ∀ x₁ y₁ x₂ y₂ : V,
          G.Adj x₁ y₁ → s(x₁, y₁) ∉ dropped →
          G.Adj x₂ y₂ → s(x₂, y₂) ∉ dropped →
          (Subtype.val ∘ σ) x₁ = (Subtype.val ∘ σ) x₂ →
          (Subtype.val ∘ σ) y₁ = (Subtype.val ∘ σ) y₂ →
          s(x₁, y₁) = s(x₂, y₂) by
        rcases hfval with ⟨hv, hw⟩ | ⟨hc1, hc2⟩
        · exact hne_a (hsuff v₁ w₁ v₂ w₂ ha₁.1 ha₁.2 ha₂.1 ha₂.2 hv hw)
        · have ha₂' : s(w₂, v₂) ∉ dropped := Sym2.eq_swap ▸ ha₂.2
          exact hne_a ((hsuff v₁ w₁ w₂ v₂ ha₁.1 ha₁.2 ha₂.1.symm ha₂'
            hc1 hc2).trans Sym2.eq_swap)
      -- Prove the suffices: 9 cases from 3×3 of hf_eq_cases
      intro x₁ y₁ x₂ y₂ hadj₁ hnot₁ hadj₂ hnot₂ hfx hfy
      rcases hf_eq_cases x₁ x₂ hfx with rfl | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · -- x₁ = x₂ (x₂ eliminated, use x₁ for both)
        rcases hf_eq_cases y₁ y₂ hfy with rfl | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · rfl
        · -- y₁ = s, y₂ = t. s(x₁, s) ∈ dropped via CN
          exfalso; exact hnot₁ (hcn_drop' x₁ y₁ hy1 (hy1 ▸ hadj₁.symm) (hy2 ▸ hadj₂.symm))
        · -- y₁ = t, y₂ = s. s(x₁, s) ∈ dropped
          exfalso; exact hnot₂ (hcn_drop' x₁ y₂ hy2 (hy2 ▸ hadj₂.symm) (hy1 ▸ hadj₁.symm))
      · -- x₁ = s, x₂ = t
        rcases hf_eq_cases y₁ y₂ hfy with rfl | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · -- y₁ = y₂ (y₂ eliminated). s(s, y₁) ∈ dropped via CN
          exfalso; exact hnot₁ (hcn_drop x₁ y₁ hx1 (hx1 ▸ hadj₁) (hx2 ▸ hadj₂))
        · -- y₁ = s, y₂ = t → s(s,s) loop
          exfalso; rw [hx1, hy1] at hadj₁; exact absurd hadj₁ G.irrefl
        · -- y₁ = t, y₂ = s → s(s,t) ∈ dropped
          exfalso; exact hnot₁ (hst_drop x₁ y₁ hx1 hy1)
      · -- x₁ = t, x₂ = s
        rcases hf_eq_cases y₁ y₂ hfy with rfl | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · -- y₁ = y₂. s(s, y₁) ∈ dropped via CN
          exfalso; exact hnot₂ (hcn_drop x₂ y₁ hx2 (hx2 ▸ hadj₂) (hx1 ▸ hadj₁))
        · -- y₁ = s, y₂ = t → s(s,t) ∈ dropped
          exfalso; exact hnot₂ (hst_drop x₂ y₂ hx2 hy2)
        · -- y₁ = t, y₂ = s → s(s,s) loop
          exfalso; rw [hx2, hy2] at hadj₂; exact absurd hadj₂ G.irrefl
    · -- surj: every G'.edge has a preimage in G.edgeFinset \ dropped
      intro b hb
      rw [mem_edgeFinset] at hb
      -- Decompose b = s(v, w) with v, w : {s}ᶜ
      revert hb
      refine Sym2.ind (fun v w hb => ?_) b
      rw [mem_edgeSet, hG'_def] at hb
      obtain ⟨hne_vw, hadj_cases⟩ := hb
      -- For each case, find the preimage
      -- Helper: given endpoint values, build the preimage edge and verify
      -- The preimage for endpoints (a, c) where a, c ≠ s:
      -- φ(s(a, c)) = s(σ a, σ c) = s(⟨a,...⟩, ⟨c,...⟩)
      -- We need σ a = v and σ c = w (as elements of {s}ᶜ).
      -- For a ≠ s: σ a = ⟨a,...⟩, so (σ a).val = a.
      -- For a = s: σ s = ⟨t,...⟩, so (σ s).val = t.
      -- So to get (σ a).val = v.val: if v.val ≠ t, pick a = v.val (≠ s since v ∈ {s}ᶜ).
      -- If v.val = t: pick a = t (giving σ t = ⟨t,...⟩) if G.Adj t w.val,
      --              or a = s (giving σ s = ⟨t,...⟩) if G.Adj s w.val.
      -- The key: after choosing the right a and c, show φ(s(a,c)) = s(v,w)
      -- by showing σ a = v and σ c = w as Subtypes (via Subtype.ext).
      -- We handle based on contractAdj cases.
      have htns : t ≠ s := hne.symm
      -- Helper: show φ(s(a, b)) = s(v, w) by Subtype.ext on each endpoint
      have hφ_eq_mk : ∀ a b : V, (σ a).val = v.val → (σ b).val = w.val →
          φ s(a, b) = s(v, w) := by
        intro a b ha hb; show Sym2.map σ s(a, b) = s(v, w)
        rw [Sym2.map_pair_eq]; exact congr_arg₂ _ (Subtype.ext ha) (Subtype.ext hb)
      -- Helper: edge s(x, y) ∉ dropped when x ≠ s and y ≠ s
      have hne_not_drop : ∀ x y : V, x ≠ s → y ≠ s → s(x, y) ∉ dropped := by
        intro x y hx hy hmem
        rw [hdropped_def, Finset.mem_union] at hmem
        rcases hmem with hmem | hmem
        · rw [Finset.mem_singleton] at hmem
          rw [Sym2.eq_iff] at hmem
          rcases hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
        · rw [hcn_edges_def, Finset.mem_image] at hmem
          obtain ⟨u, _, heq⟩ := hmem
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      -- Helper: s(s, y) ∉ dropped when ¬G.Adj t y and y ≠ t
      have hs_not_drop : ∀ y : V, y ≠ t → ¬G.Adj t y → s(s, y) ∉ dropped := by
        intro y hyt hntadj hmem
        rw [hdropped_def, Finset.mem_union] at hmem
        rcases hmem with hmem | hmem
        · rw [Finset.mem_singleton] at hmem
          rw [Sym2.eq_iff] at hmem
          rcases hmem with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hyt rfl
          · exact hne rfl
        · rw [hcn_edges_def, Finset.mem_image] at hmem
          obtain ⟨u, hu, heq⟩ := hmem
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Set.mem_toFinset, G.mem_commonNeighbors] at hu; exact hntadj hu.2
          · exact hs_not_cn hu
      rcases hadj_cases with ⟨hvt, hor⟩ | ⟨hwt, hor⟩ | ⟨hvnt, hwnt, hadj_orig⟩
      · -- Case 1: v.val = t
        have hwns : (w : V) ≠ s := w.prop
        have hwv : w.val ≠ t := fun h => hne_vw (Subtype.ext (hvt.trans h.symm))
        by_cases htw : G.Adj t w.val
        · exact ⟨s(t, w.val), Finset.mem_sdiff.mpr
            ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr htw), hne_not_drop t w.val htns hwns⟩,
            hφ_eq_mk t w.val (by rw [hσ_val_ne t htns]; exact hvt.symm)
              (by rw [hσ_val_ne w.val hwns])⟩
        · exact ⟨s(s, w.val), Finset.mem_sdiff.mpr
            ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (hor.resolve_left htw)),
             hs_not_drop w.val hwv htw⟩,
            hφ_eq_mk s w.val (by rw [hσ_val_s]; exact hvt.symm)
              (by rw [hσ_val_ne w.val hwns])⟩
      · -- Case 2: w.val = t (symmetric)
        have hvns : (v : V) ≠ s := v.prop
        have hvw : v.val ≠ t := fun h => hne_vw (Subtype.ext (h.trans hwt.symm))
        by_cases htv : G.Adj t v.val
        · exact ⟨s(v.val, t), Finset.mem_sdiff.mpr
            ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr htv.symm), hne_not_drop v.val t hvns htns⟩,
            hφ_eq_mk v.val t (by rw [hσ_val_ne v.val hvns])
              (by rw [hσ_val_ne t htns]; exact hwt.symm)⟩
        · have hsv : G.Adj s v.val := by
            rcases hor with h | h
            · exfalso; exact absurd h.symm htv
            · exact h.symm
          refine ⟨s(v.val, s), Finset.mem_sdiff.mpr
            ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr hsv.symm), ?_⟩,
            hφ_eq_mk v.val s (by rw [hσ_val_ne v.val hvns])
              (by rw [hσ_val_s]; exact hwt.symm)⟩
          rw [Sym2.eq_swap]; exact hs_not_drop v.val hvw htv
      · -- Case 3: v.val ≠ t, w.val ≠ t, G.Adj v.val w.val
        exact ⟨s(v.val, w.val), Finset.mem_sdiff.mpr
          ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr hadj_orig),
           hne_not_drop v.val w.val v.prop w.prop⟩,
          hφ_eq_mk v.val w.val (by rw [hσ_val_ne v.val v.prop])
            (by rw [hσ_val_ne w.val w.prop])⟩
  -- Conclude: use card_sdiff_add_card_eq_card
  have hfinal := Finset.card_sdiff_add_card_eq_card hdropped_sub
  linarith

/-- **Contraction preserves ε-density when CN is small**: If `|E(G)| ≥ k·|V|`
and `|CN(s,t)| < k`, then the contraction `G/{s,t}` has `|E'| ≥ k·(|V|-1)`. -/
private lemma contractAdj_preserves_density (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (hadj : G.Adj s t) (hne : s ≠ t)
    (k : ℕ) (hε : k * Fintype.card V ≤ G.edgeFinset.card)
    (hcn : Fintype.card (G.commonNeighbors s t) < k) :
    k * Fintype.card ({s}ᶜ : Set V) ≤
      (G.contractAdj s t hadj).edgeFinset.card := by
  rw [card_contractAdj_vertices]
  -- heq: contract + 1 + CN = |E|.  hε: k*|V| ≤ |E|.  hcn: CN < k.
  -- Need: k * (|V| - 1) ≤ contract.
  -- k*(|V|-1) + 1 + CN ≤ k*(|V|-1) + k = k*|V| ≤ |E| = contract + 1 + CN.
  have heq := card_edgeFinset_contractAdj G s t hadj hne
  have hV1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hrewrite : k * (Fintype.card V - 1) + k = k * Fintype.card V := by
    nlinarith [Nat.sub_add_cancel hV1]
  linarith

/-- **Dense minors have the common-neighbours bound** (Diestel §7.2):
If `|E| ≥ k · |V|` and `|V| > 0`, then there exists a minor `G'` of `G`
(on vertex type `V'` in the same universe) satisfying:
  (1) `|E'| ≥ k · |V'|`
  (2) `|V'| > 0`
  (3) Every edge `{v, w}` of `G'` has `|CN(v,w)| ≥ k`
  (4) `K_h`-minor-freeness transfers from `G` to `G'`

Proved by well-founded induction on `|V|`: if some edge has `CN < k`,
contract it (the density is preserved) and recurse on a smaller vertex type. -/
private theorem exists_dense_minor_with_cn_bound :
    ∀ (n : ℕ) (k : ℕ)
    (V' : Type u_1) [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj],
    Fintype.card V' ≤ n →
    0 < Fintype.card V' →
    k * Fintype.card V' ≤ G'.edgeFinset.card →
    ∃ (V'' : Type u_1) (_ : Fintype V'') (_ : DecidableEq V'')
      (G'' : SimpleGraph V'') (_ : DecidableRel G''.Adj),
      0 < Fintype.card V'' ∧
      k * Fintype.card V'' ≤ G''.edgeFinset.card ∧
      (∀ v w : V'', G''.Adj v w → k ≤ Fintype.card (G''.commonNeighbors v w)) ∧
      (∀ h : ℕ, G'.IsKMinorFree h → G''.IsKMinorFree h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k V' _ _ G' _ hn hV' hε
  -- Check if every edge already has CN ≥ k
  by_cases hcn : ∀ v w : V', G'.Adj v w → k ≤ Fintype.card (G'.commonNeighbors v w)
  · -- Already done
    exact ⟨V', inferInstance, inferInstance, G', inferInstance, hV', hε, hcn,
      fun _ hf => hf⟩
  · -- Some edge has CN < k; contract it
    push_neg at hcn
    obtain ⟨s, t, hadj, hlt⟩ := hcn
    have hne : s ≠ t := hadj.ne
    have hV'ge2 : 2 ≤ Fintype.card V' := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← Nat.lt_iff_add_one_le]
      exact Fintype.one_lt_card_iff.mpr ⟨s, t, hne⟩
    have hcard_pos : 0 < Fintype.card ({s}ᶜ : Set V') := by
      rw [card_contractAdj_vertices]; omega
    have hcard_lt : Fintype.card ({s}ᶜ : Set V') < n := by
      rw [card_contractAdj_vertices]; omega
    have hε' := contractAdj_preserves_density G' s t hadj hne k hε hlt
    obtain ⟨V'', _, _, G'', _, hV'', hε'', hcn'', htrans''⟩ :=
      ih _ hcard_lt k ({s}ᶜ : Set V')
        (G'.contractAdj s t hadj) (le_refl _) hcard_pos hε'
    exact ⟨V'', inferInstance, inferInstance, G'', inferInstance, hV'', hε'', hcn'',
      fun h hfree => htrans'' h
        (IsHMinorFree.minor hfree (contractAdj_isMinor G' s t hadj))⟩

/-- **Step 2/3/4 combined**: The inductive step -- if the average degree is high enough
and h >= 3, then G contains K_h as a minor.

Uses `exists_dense_minor_with_cn_bound` to extract a dense minor where every
edge has `|CN| ≥ 2^{h-3}`. In that minor:
- `exists_vertex_high_degree` (Step 1) finds a vertex `v` of high degree
- `commonNeighbors_implies_induced_degree` + `neighborhood_density` (Step 2)
  give density in `G'[N(v)]`
- The IH (Step 3) gives a `K_{h-1}` minor in `G'[N(v)]`
- `extend_minor_from_neighborhood` (Step 4) extends to `K_h` -/
private lemma averageDegree_inductive_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (hh : 2 ≤ h) (hV : 0 < Fintype.card V)
    (havg : 2 ^ (h - 2) * Fintype.card V ≤ 2 * G.edgeFinset.card)
    (hh3 : 3 ≤ h)
    (ih : ∀ h' : ℕ, h' < h → 2 ≤ h' →
      ∀ (V' : Type u_1) [Fintype V'] [DecidableEq V']
      (G' : SimpleGraph V') [DecidableRel G'.Adj],
      0 < Fintype.card V' →
      2 ^ (h' - 2) * Fintype.card V' ≤ 2 * G'.edgeFinset.card →
      ¬ G'.IsKMinorFree h') :
    ¬ G.IsKMinorFree h := by
  -- Convert avg-degree condition to ε-form: 2^(h-3) * |V| ≤ |E|
  have hk : 2 ^ (h - 3) * Fintype.card V ≤ G.edgeFinset.card := by
    have hpow : 2 * 2 ^ (h - 3) = 2 ^ (h - 2) := by
      rw [show h - 2 = (h - 3) + 1 from by omega, pow_succ, mul_comm]
    nlinarith
  -- Extract a dense minor with CN ≥ 2^(h-3) for every edge
  obtain ⟨V₀, _, _, G₀, _, hV₀, hε₀, hcn₀, htrans₀⟩ :=
    exists_dense_minor_with_cn_bound (Fintype.card V) (2 ^ (h - 3)) V G
      (le_refl _) hV hk
  -- Convert back to 2|E| form
  have havg₀ : 2 ^ (h - 2) * Fintype.card V₀ ≤ 2 * G₀.edgeFinset.card := by
    have hpow : 2 * 2 ^ (h - 3) = 2 ^ (h - 2) := by
      rw [show h - 2 = (h - 3) + 1 from by omega, pow_succ, mul_comm]
    nlinarith
  -- Step 1: Get a high-degree vertex in G₀
  obtain ⟨v, hv⟩ := exists_vertex_high_degree G₀ (2 ^ (h - 2)) hV₀ havg₀
  -- Step 2: Use the CN bound for high induced degree in G₀[N(v)]
  have hmin_induced : ∀ w : G₀.neighborSet v,
      2 ^ (h - 1 - 2) ≤ (G₀.induce (G₀.neighborSet v)).degree w := by
    intro w
    have hexp : h - 1 - 2 = h - 3 := by omega
    rw [hexp]
    apply commonNeighbors_implies_induced_degree
    exact hcn₀ v w w.prop
  have hdensity := neighborhood_density G₀ v h hh3 hv hmin_induced
  have hNv_pos := neighborhood_nonempty G₀ v h hh3 hv
  -- Step 3: Apply IH for K_{h-1}
  have hminor := ih (h - 1) (by omega) (by omega)
    ↥(G₀.neighborSet v) (G₀.induce (G₀.neighborSet v)) hNv_pos hdensity
  -- Step 4: Extend and transfer
  have hG₀_not_free := extend_minor_from_neighborhood G₀ v h hh3 hminor
  intro hfree
  exact hG₀_not_free (htrans₀ h hfree)

/-! ### Main theorem: average degree forces complete minor -/

/-- **Diestel Proposition 7.2.3** (auxiliary, universe-polymorphic):
If the average degree d(G) = 2|E|/|V| >= 2^(h-2), then G contains K_h as a minor.

This is the main inductive engine, proved by strong induction on h with
quantification over all vertex types, so that the inductive hypothesis
applies to induced subgraphs (which have different vertex types). -/
private theorem averageDegree_forces_complete_minor_aux :
    ∀ (h : ℕ), 2 ≤ h →
    ∀ (V' : Type*) [Fintype V'] [DecidableEq V']
      (G' : SimpleGraph V') [DecidableRel G'.Adj],
    0 < Fintype.card V' →
    2 ^ (h - 2) * Fintype.card V' ≤ 2 * G'.edgeFinset.card →
    ¬ G'.IsKMinorFree h := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro hh V' _ _ G' _ hV' havg
  rcases (show h = 2 ∨ 3 ≤ h by omega) with rfl | hh3
  · -- Base case h = 2: d(G) ≥ 1 means G has an edge, hence K₂ minor
    simp only [show (2 : ℕ) - 2 = 0 from rfl, pow_zero, one_mul] at havg
    have hedge : 0 < G'.edgeFinset.card := by omega
    have hne : G' ≠ ⊥ := edgeFinset_nonempty.mp (Finset.card_pos.mp hedge)
    obtain ⟨v, w, hadj⟩ := exists_adj_of_ne_bot G' hne
    intro hfree
    exact hfree ⟨MinorModel.ofEdge G' hadj⟩
  · -- Inductive case h ≥ 3: delegate to the decomposed lemma
    exact averageDegree_inductive_step G' h hh hV' havg hh3
      (fun h' hlt hh' V'' _ _ G'' _ hV'' havg'' => ih h' hlt hh' V'' G'' hV'' havg'')

/-- **Diestel Proposition 7.2.3**: If the average degree d(G) = 2|E|/|V| >= 2^(h-2),
then G contains K_h as a minor. Stated contrapositively: high average degree implies
G is NOT K_h-minor-free.

The condition `2^(h-2) * |V| <= 2 * |E|` is equivalent to `d(G) >= 2^(h-2)`.

**Base case (h = 2)** is fully proved: d(G) ≥ 1 implies G has an edge, giving a K₂ minor.

**Inductive step (h ≥ 3)** is decomposed into helper lemmas:
- `maxDegree_ge_of_avg_bound`: finds a high-degree vertex
- `extend_minor_from_neighborhood`: extends K_{h-1} minor to K_h
- `averageDegree_inductive_step`: combines steps with the IH

All components are fully proved, including the edge-count formula for contraction
(`card_edgeFinset_contractAdj`): `|E(G/{s,t})| + 1 + |CN(s,t)| = |E(G)|`. -/
theorem averageDegree_forces_complete_minor (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (hh : 2 ≤ h)
    (hV : 0 < Fintype.card V)
    (havg : 2 ^ (h - 2) * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ¬ G.IsKMinorFree h :=
  averageDegree_forces_complete_minor_aux h hh V G hV havg

/-! ### Contrapositive: K_h-minor-free implies bounded average degree -/

/-- If G is K_h-minor-free (h >= 2), then 2|E| < 2^(h-2) * |V|.
This is the contrapositive of `averageDegree_forces_complete_minor`. -/
theorem IsKMinorFree.two_mul_edges_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (hh : 2 ≤ h)
    (hV : 0 < Fintype.card V)
    (hfree : G.IsKMinorFree h) :
    2 * G.edgeFinset.card < 2 ^ (h - 2) * Fintype.card V := by
  by_contra hle
  push Not at hle
  exact averageDegree_forces_complete_minor G h hh hV hle hfree

end SimpleGraph
