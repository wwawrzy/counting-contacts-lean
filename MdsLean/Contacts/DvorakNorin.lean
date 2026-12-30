/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandModels
import MdsLean.Contacts.ListObstruction

/-!
# Theorem 1.5 of the manuscript, Dvořák and Norin

Z. Dvořák and S. Norin, *Islands in minor-closed classes. I. Bounded
treewidth and separators*, arXiv:1710.02727, Lemma 5, Theorem 7
and Corollary 8.

The manuscript states this result without a proof. We prove precisely
the bounded-treewidth list version. We follow the list obstruction
and the reduction to small islands. For the island assertion we use
nested cuts and Menger's theorem, without introducing percolation
or proving the full set of equivalences in the cited paper.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t m w : ℕ}

/-- A sufficient island size. It depends only on the width bound,
the list size and the common order parameter of the excluded graphs. -/
def islandSize (w t m : ℕ) :=
  scale (w + 1) m (chainLength (w + 1) (markLength (w + 1) t m))

/-- The bounded-treewidth island assertion needed in Theorem 1.5.
A failure gives nested separations, then linked cuts, and finally
one of the two excluded minors. -/
theorem small_island [Nonempty V] (ht : 1 ≤ t) (hw : G.treeWidth ≤ w)
    (bip : ¬ (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G)
    (fan : ¬ (joined (⊥ : SimpleGraph (Fin (t - 1))) (pathGraph m)).IsMinor G) :
    HasIsland G t (islandSize w t m) := by
  obtain ⟨ι, T, D, width⟩ := G.exists_treeDecomposition_isWidthLE_treeWidth
  have bound (i) : (D.bag i).toFinset.card ≤ w + 1 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact (width.mono hw i).2
  by_contra none
  let n := markLength (w + 1) t m
  obtain ⟨C⟩ := long_sequence (n := chainLength (w + 1) n) ht bound bip none
  obtain ⟨q, hq, ⟨L⟩⟩ := aligned C
  exact (forced_minor (t := t) (m := m) L hq none).elim bip fan

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}

/-- Minor closure excludes both graphs as minors of each member.
Use the same island bound in every induced subgraph and color by
successively removing and reinserting islands. -/
theorem lists_of_exclusions (hF : MinorClosed F) (width : BoundedWidth F)
    (ht : 1 ≤ t) (excluded : ColoringExclusions F t) : ClusteredLists F t := by
  obtain ⟨m, _, bip, fan⟩ := excluded
  obtain ⟨w, hw⟩ := width
  apply color_of_islands (b := islandSize w t m) hF ht
  intro V _ G hG hV
  exact small_island ht (hw V G hG)
    (fun h => bip (hF V _ G _ hG h)) (fun h => fan (hF V _ G _ hG h))

/-- Theorem 1.5 of the manuscript, due to Dvořák and Norin.
The two directions are proved here for every positive integer t. -/
theorem dvorak_norin (hF : MinorClosed F) (width : BoundedWidth F) (t : ℕ) (ht : 1 ≤ t) :
    ClusteredLists F t ↔ ColoringExclusions F t :=
  ⟨list_obstruction ht, lists_of_exclusions hF width ht⟩

end Islands
end SimpleGraph.Contacts
