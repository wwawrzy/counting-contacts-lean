/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.SumsOfContacts
import MdsLean.Contacts.Regions

/-!
# Planar facts used before Lemma 2.1

The rotation system completes every planar graph with at least three
vertices to a triangulation. We count its actual faces by grouping the
directed edges in threes. The two sides of an edge use its two directions.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Sphere

variable {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T) {x y : V}

/-- One face is the set of its three directed sides, with the face on
their right. This also distinguishes the two faces for order three. -/
def faceSides (x y : V) : Finset (V × V) :=
  {(x, y), (y, S.next x y), (S.next x y, x)}

theorem turn_sides (h : T.Adj x y) :
    S.faceSides x y = S.faceSides y (S.next x y) := by
  ext d
  simp only [faceSides, S.face h, mem_insert, mem_singleton]
  tauto

theorem three_sides (h : T.Adj x y) : (S.faceSides x y).card = 3 := by
  have ne := S.next_distinct h
  have a : (x, y) ∉ ({(y, S.next x y), (S.next x y, x)} : Finset (V × V)) := by
    simp [h.ne, h.ne.symm]
  have b : (y, S.next x y) ∉ ({(S.next x y, x)} : Finset (V × V)) := by
    simp [ne.1]
  rw [faceSides, card_insert_of_notMem a, card_insert_of_notMem b, card_singleton]

/-- Every dart belongs to just one face. The three choices of its
initial side all give the same set of darts. -/
theorem darts_of_face (h : T.Adj x y) :
    ((rows (nbr T)).filter fun d => S.faceSides d.1 d.2 = S.faceSides x y) =
      S.faceSides x y := by
  ext ⟨u, v⟩
  rw [mem_filter, mem_rows, mem_nbr]
  constructor
  · rintro ⟨_, e⟩
    change S.faceSides u v = S.faceSides x y at e
    rw [← e]
    exact mem_insert_self _ _
  · intro hd
    simp only [faceSides, mem_insert, mem_singleton] at hd
    rcases hd with e | e | e
    · cases e
      exact ⟨h, rfl⟩
    · cases e
      exact ⟨S.second h, (S.turn_sides h).symm⟩
    · cases e
      refine ⟨(S.first h).symm, ?_⟩
      change S.faceSides (S.next x y) x = S.faceSides x y
      rw [S.turn_sides (S.first h).symm, S.back h]

/-- Counting the darts by their faces gives the number of triangular
faces, including the outer face. -/
theorem face_total : (regions T S.faceSides).card + 4 = 2 * Fintype.card V := by
  let code := fun d : V × V => S.faceSides d.1 d.2
  have count : (rows (nbr T)).card = ∑ F ∈ regions T S.faceSides,
      ((rows (nbr T)).filter fun d => code d = F).card :=
    card_eq_sum_card_fiberwise (f := code) (t := regions T S.faceSides) (by
      rintro ⟨x, y⟩ h
      exact mem_regions.mpr ⟨x, y, mem_nbr.mp (mem_rows.mp h), rfl⟩)
  have size (F) (hF : F ∈ regions T S.faceSides) :
      ((rows (nbr T)).filter fun d => code d = F).card = 3 := by
    obtain ⟨x, y, h, rfl⟩ := mem_regions.mp hF
    exact (congrArg Finset.card (S.darts_of_face h)).trans (S.three_sides h)
  rw [card_rows, sum_congr rfl size, sum_const, smul_eq_mul] at count
  have := S.size
  omega

end Sphere

/-- Written with the Mathlib bipartiteness predicate, without requiring
a particular partition. Any isolated vertices can go on the second side. -/
theorem bipartite_edge_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPlanar) (hn : 3 ≤ Fintype.card V) (bip : G.IsBipartite) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  obtain ⟨A, B, AB⟩ := bip.exists_isBipartiteWith
  let X := univ.filter (· ∈ A)
  have left (i : V) : i ∈ X ↔ i ∈ A := by simp [X]
  have right (i : V) (hi : i ∈ B) : i ∈ Xᶜ :=
    mem_compl.mpr (fun h => Set.disjoint_left.mp AB.disjoint ((left i).mp h) hi)
  apply bipartite_planar_edges (X := X) hG _ hn
  refine ⟨?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ h h' => mem_compl.mp h' h
  · intro x y he
    rcases AB.mem_of_adj he with h | h
    · exact .inl ⟨(left x).mpr h.1, right y h.2⟩
    · exact .inr ⟨right x h.1, (left y).mpr h.2⟩

end SimpleGraph.Contacts
