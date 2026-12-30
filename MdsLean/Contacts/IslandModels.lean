/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandIntervals
import MdsLean.Contacts.IslandMarks

/-!
# The two forbidden minors from a linkage and its marks

Keep the same t disjoint paths. If enough marks avoid all t paths,
contract the paths and keep singleton marks. If one path contains
enough marks, split that path at the marks and contract the other
paths. This proves exactly the required alternative, including t = 1.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

variable {V : Type} {G : SimpleGraph V} {q t m : ℕ}

/-- Contract the selected paths, one for each independent vertex,
and use the given branch sets on the other side of the join. -/
theorem join_model (P : Linkage G q) {a : Fin t → Fin q} (inj : Function.Injective a)
    (J : SimpleGraph (Fin m)) (B : Fin m → Set V)
    (nonempty : ∀ i, (B i).Nonempty)
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (connected : ∀ i, (G.induce (B i)).Connected)
    (adjacent : ∀ i j, J.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (separate : ∀ i j, Disjoint (P.track (a i)).vertices (B j))
    (cross : ∀ j i, ∃ x ∈ B j, ∃ y ∈ (P.track (a i)).vertices, G.Adj x y) :
    (joined (⊥ : SimpleGraph (Fin t)) J).IsMinor G := by
  let branches := Sum.elim (fun i => (P.track (a i)).vertices) B
  refine ⟨⟨branches, ?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact (P.track (a i)).nonempty
    exact nonempty j
  · rintro (i | j) (i' | j') h
    · exact P.separate _ _ fun eq => h (congrArg Sum.inl (inj eq))
    · exact separate i j'
    · exact (separate i' j).symm
    exact apart j j' (fun eq => h (congrArg Sum.inr eq))
  · rintro (i | j)
    · exact (P.track (a i)).connected
    exact connected j
  rintro (i | j) (i' | j') e
  · exact e.elim
  · obtain ⟨x, hx, y, hy, adj⟩ := cross j' i
    exact ⟨y, hy, x, hx, adj.symm⟩
  · exact cross j i'
  exact adjacent j j' e

/-- If m marks avoid the selected t paths, the marks themselves
give singleton branch sets on the other side. -/
theorem outside_model {P : Linkage G q} {a : Fin t → Fin q} (inj : Function.Injective a)
    {S : Finset V} (size : m ≤ S.card)
    (out : ∀ x ∈ S, ∀ i, x ∉ (P.track (a i)).vertices)
    (cross : ∀ x ∈ S, ∀ i, ∃ y ∈ (P.track (a i)).vertices, G.Adj x y) :
    (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G := by
  obtain ⟨v, vi, hv⟩ := select size
  have eq : completeBipartiteGraph (Fin t) (Fin m) =
      joined (⊥ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin m)) := by
    ext (i | j) (i' | j') <;> simp [joined, completeBipartiteGraph]
  rw [eq]
  refine join_model P inj ⊥ (fun j => {v j}) (fun j => ⟨v j, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun i j h => Set.disjoint_singleton.mpr (fun e => h (vi e))
  · intro j
    haveI : Nonempty (↥({v j} : Set V)) := ⟨⟨v j, rfl⟩⟩
    exact Connected.of_subsingleton
  · exact fun _ _ e => e.elim
  · exact fun i j => Set.disjoint_singleton_right.mpr (out _ (hv j) i)
  exact fun j i => ⟨v j, rfl, cross _ (hv j) i⟩

/-- If m marks lie on one of the selected paths, use consecutive
segments of that path. The other t - 1 paths are disjoint from all
these segments and see a mark in each one. -/
theorem along_model {P : Linkage G q} {a : Fin t → Fin q} (inj : Function.Injective a)
    (d : Fin t) {S : Finset V} (size : m ≤ S.card)
    (along : (S : Set V) ⊆ (P.track (a d)).vertices)
    (cross : ∀ x ∈ S, ∀ i, ∃ y ∈ (P.track (a i)).vertices, G.Adj x y) :
    (joined (⊥ : SimpleGraph (Fin (t - 1))) (pathGraph m)).IsMinor G := by
  let L := P.track (a d)
  obtain ⟨f, mono, good⟩ := L.ordered_marks along size
  have len (i) := (good i).1
  have count : t - 1 ≤ (univ.erase d).card := by simp
  obtain ⟨r, ri, hr⟩ := select count
  refine join_model P (inj.comp ri) (pathGraph m) (L.part f)
    (fun j => ⟨_, L.part_start mono len j⟩) (L.part_disjoint f)
    (L.part_connected mono len) (L.part_adjacent mono len) ?_ ?_
  · intro i j
    have ne : a (r i) ≠ a d := fun h => (mem_erase.mp (hr i)).1 (inj h)
    exact Disjoint.mono_right (L.part_sub f j) (P.separate _ _ ne)
  exact fun j i => ⟨_, L.part_start mono len j, cross _ (good j).2 (r i)⟩

/-- Separate the marks on each of the t paths from those off all
paths. One of the t + 1 sets is large enough. -/
theorem one_model {P : Linkage G q} {a : Fin t → Fin q} (inj : Function.Injective a)
    {S : Finset V} (size : (t + 1) * m < S.card)
    (cross : ∀ x ∈ S, ∀ i, ∃ y ∈ (P.track (a i)).vertices, G.Adj x y) :
    (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G ∨
    (joined (⊥ : SimpleGraph (Fin (t - 1))) (pathGraph m)).IsMinor G := by
  let A (i) := S.filter fun x => x ∈ (P.track (a i)).vertices
  let B := S.filter fun x => ∀ i, x ∉ (P.track (a i)).vertices
  by_cases outside : m ≤ B.card
  · exact .inl (outside_model inj outside (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => cross x (mem_filter.mp hx).1))
  by_cases along : ∃ i, m ≤ (A i).card
  · obtain ⟨i, hi⟩ := along
    exact .inr (along_model inj i hi (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => cross x (mem_filter.mp hx).1))
  have sub : S ⊆ univ.biUnion A ∪ B := by
    intro x hx
    by_cases h : ∃ i, x ∈ (P.track (a i)).vertices
    · obtain ⟨i, hi⟩ := h
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx, fun i hi => h ⟨i, hi⟩⟩)
  have total := (card_le_card sub).trans (card_union_le _ _)
  have least (i) (_ : i ∈ univ) : (A i).card ≤ m := le_of_not_gt (fun h => along ⟨i, h.le⟩)
  have upper := card_biUnion_le_card_mul univ A m least
  rw [card_univ, Fintype.card_fin] at upper
  rw [Nat.succ_mul] at size
  omega

variable [Fintype V] {b p : ℕ}

/-- A sufficient number of cuts for the two pigeonhole arguments. -/
def markLength (p t m : ℕ) := (2 ^ p * ((t + 1) * m) + 1) * 4

/-- All gaps are small. Without a small island they give marked
vertices and hence one of the two forbidden minors. -/
theorem forced_minor (C : LinkedCuts G b q (markLength p t m)) (hq : q ≤ p)
    (none : ¬ HasIsland G t b) :
    (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G ∨
    (joined (⊥ : SimpleGraph (Fin (t - 1))) (pathGraph m)).IsMinor G := by
  obtain ⟨S, size, many⟩ := C.marks none
  have large : 2 ^ q * ((t + 1) * m) < S.card := by
    rw [size]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq))
  obtain ⟨T, a, hT, inj, cross⟩ := common_paths large many
  exact one_model inj hT cross

end Islands
end SimpleGraph.Contacts
