/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandBags

/-!
# Finding a region of controlled size

In the absence of a small island, every small component remaining
after a split has a vertex with at least t neighbors in the splitting
bag. Counting such vertices, using the excluded complete bipartite
graph, gives a bound independent of the order of the input graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

open Wagner

variable {V ι : Type} {G : SimpleGraph V} {T : SimpleGraph ι}
  {D : G.TreeDecomposition T} {R S : Finset V} {m t p b k : ℕ}

/-- Choose n distinct elements of a sufficiently large finite set. -/
theorem select {α : Type} {X : Finset α} {n : ℕ} (h : n ≤ X.card) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∈ X := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ↥X) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨fun i => (e i).val, fun _ _ h' => e.injective (Subtype.ext h'), fun i => (e i).property⟩

/-- Two sets with all the edges between them give the required minor. -/
theorem complete_between (hR : t ≤ R.card) (hS : m ≤ S.card)
    (edges : ∀ a ∈ R, ∀ b ∈ S, G.Adj a b) :
    (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G := by
  obtain ⟨f, injF, inF⟩ := select hR
  obtain ⟨g, injG, inG⟩ := select hS
  have adj (i j) := edges _ (inF i) _ (inG j)
  apply minor_of_map (φ := Sum.elim f g)
  · rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (injF h)
    · exact ((adj i j').ne h).elim
    · exact ((adj i' j).ne h.symm).elim
    · exact congrArg Sum.inr (injG h)
  · rintro (i | j) (i' | j') h
    · simp [completeBipartiteGraph] at h
    · exact adj i j'
    · exact (adj i' j).symm
    · simp [completeBipartiteGraph] at h

variable [Fintype V]

/-- At most 2^p m vertices have t or more neighbors in a given
set of size at most p. Otherwise m of them have the same neighbors
in that set and give a complete bipartite graph. -/
theorem many_in_bag (exclude : ¬ (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G)
    (hR : R.card ≤ p) (large : ∀ x ∈ S, t ≤ (nbr G x ∩ R).card) :
    S.card ≤ 2 ^ p * m := by
  by_contra! h
  let f (x : V) := nbr G x ∩ R
  have maps (x) (_ : x ∈ S) : f x ∈ R.powerset := mem_powerset.mpr inter_subset_right
  have big : R.powerset.card * m < S.card := by
    rw [card_powerset]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) hR)) h
  obtain ⟨K, _, size⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt size)
  obtain ⟨hxS, hxK⟩ := mem_filter.mp hx
  have hK : t ≤ K.card := hxK ▸ (show t ≤ (f x).card from large x hxS)
  refine exclude (complete_between hK size.le ?_)
  intro a ha y hy
  have eq := (mem_filter.mp hy).2
  exact (mem_nbr.mp (mem_inter.mp (show a ∈ f y by rwa [eq])).1).symm

/-- Failure of the island condition supplies a vertex with at least t
outside neighbors in each nonempty set of at most b vertices. -/
theorem witness (none : ¬ HasIsland G t b) (h : R.Nonempty) (size : R.card ≤ b) :
    ∃ x ∈ R, t ≤ (nbr G x \ R).card := by
  by_contra! bad
  exact none ⟨R, h, size, bad⟩

/-- An upper bound for a region whose components after one split
have at most k vertices each. -/
def bound (p m k : ℕ) := p + 2 ^ p * m * k

/-- The selected region is minimal among the regions with more
than k vertices. Thus all its pieces after a split have size at most k.
Each piece contains a witness, and all its outside neighbors lie
in the splitting bag. Count the witnesses and cover by their pieces. -/
theorem bound_minimal (width : ∀ i, (D.bag i).toFinset.card ≤ p)
    (exclude : ¬ (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G)
    (none : ¬ HasIsland G t b) (hk : k ≤ b)
    (hR : Region D R) (minimal : ∀ C ⊂ R, Region D C → C.card ≤ k) :
    R.card ≤ bound p m k := by
  obtain ⟨i, guardI, u, hu, ui⟩ := split_bag D hR
  let B := (D.bag i).toFinset
  let X := R \ B
  have proper : X ⊂ R := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    exact (mem_sdiff.mp (h hu)).2 (Set.mem_toFinset.mpr ui)
  have size (x) (hx : x ∈ X) : (piece G X x).card ≤ k := by
    apply minimal _ (Finset.ssubset_of_subset_of_ssubset (piece_sub hx) proper)
    exact ⟨⟨x, in_piece⟩, piece_link hx, i, piece_guard guardI hx⟩
  let Y := X.filter fun x => t ≤ (nbr G x ∩ B).card
  have count : Y.card ≤ 2 ^ p * m :=
    many_in_bag exclude (width i) fun x hx => (mem_filter.mp hx).2
  have cover : X ⊆ Y.biUnion (piece G X) := by
    intro x hx
    obtain ⟨y, hy, outside⟩ := witness none ⟨x, in_piece⟩ ((size x hx).trans hk)
    have sub : nbr G y \ piece G X x ⊆ nbr G y ∩ B := by
      intro z hz
      obtain ⟨adj, out⟩ := mem_sdiff.mp hz
      exact mem_inter.mpr ⟨adj, Set.mem_toFinset.mpr
        (piece_guard guardI hx y hy z out (mem_nbr.mp adj))⟩
    have memY : y ∈ Y := mem_filter.mpr ⟨piece_sub hx hy, outside.trans (card_le_card sub)⟩
    exact mem_biUnion.mpr ⟨y, memY, piece_symm hx hy⟩
  have sub : R ⊆ B ∪ X := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
  have small := card_biUnion_le_card_mul Y (piece G X) k
    (fun x hx => size x (mem_filter.mp hx).1)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (width i) ((card_le_card cover).trans
      (small.trans (Nat.mul_le_mul_right k count)))))

/-- Find a region of controlled size inside a given large region. -/
theorem find_region (width : ∀ i, (D.bag i).toFinset.card ≤ p)
    (exclude : ¬ (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G)
    (none : ¬ HasIsland G t b) (hk : k ≤ b)
    (hR : Region D R) (large : k < R.card) :
    ∃ C ⊆ R, Region D C ∧ k < C.card ∧ C.card ≤ bound p m k := by
  let Z := R.powerset.filter fun C => Region D C ∧ k < C.card
  have start : R ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hR, large⟩
  obtain ⟨C, hC, minC⟩ := Z.exists_min_image card ⟨R, start⟩
  obtain ⟨sub, good, size⟩ := mem_filter.mp hC
  refine ⟨C, mem_powerset.mp sub, good, size, bound_minimal width exclude none hk good ?_⟩
  intro U small regionU
  by_contra! h
  have mem : U ∈ Z := mem_filter.mpr
    ⟨mem_powerset.mpr (small.1.trans (mem_powerset.mp sub)), regionU, h⟩
  exact (card_lt_card small).not_ge (minC U mem)

end Islands
end SimpleGraph.Contacts
