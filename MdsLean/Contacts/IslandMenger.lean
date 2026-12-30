/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandCuts
import MdsLean.SimpleGraph.Connectivity.Menger

/-!
# Menger's theorem between the ends of a sequence of cuts

We use the fully vertex-disjoint version, also when the end bags
intersect. A small separator can be placed between the given cuts
without increasing its order. Otherwise there are enough disjoint
paths to meet every vertex of every separator.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p b n m k : ℕ}

namespace Cut

variable {A B C : Cut G}

/-- Any walk crossing a cut meets its separator. -/
theorem hit (C : Cut G) (w : G.Walk x y) (hx : x ∉ C.right) (hy : y ∉ C.left) :
    ∃ z ∈ w.support, z ∈ C.middle := by
  induction w with
  | @nil u => exact ⟨u, by simp, mem_middle.mpr ⟨hy, hx⟩⟩
  | @cons u v z e w ih =>
    rw [Walk.support_cons]
    by_cases h : u ∈ C.left
    · obtain ⟨a, ha, mid⟩ := ih (fun hv => C.no_edge h hv e) hy
      exact ⟨a, List.mem_cons_of_mem _ ha, mid⟩
    exact ⟨u, List.mem_cons_self .., mem_middle.mpr ⟨h, hx⟩⟩

/-- A separator of the two end bags gives a cut of at most the same
order between the end cuts. Start with reachability from the first
bag after deleting S. Then restore the open sides of the end cuts. -/
theorem between {S : Finset V} (ab : A.Before B)
    (sep : G.IsABSeparator A.middle B.middle S) :
    ∃ C : Cut G, A.Before C ∧ C.Before B ∧ C.middle.card ≤ S.card := by
  let L (v : V) := ∃ a ∈ A.middle, ∃ w : G.Walk v a, ∀ u ∈ w.support, u ∉ S
  have source (v) (ha : v ∈ A.middle) (hs : v ∉ S) : L v :=
    ⟨v, ha, .nil, by simpa⟩
  have target (v) (hb : v ∈ B.middle) : ¬ L v := by
    rintro ⟨a, ha, w, miss⟩
    obtain ⟨u, hu, hs⟩ := walk_hits_separator sep ha hb w.reverse
    exact miss u (by simpa using hu) hs
  have step {u v} (hu : L u) (hv : v ∉ S) (e : G.Adj u v) : L v := by
    obtain ⟨a, ha, w, miss⟩ := hu
    refine ⟨a, ha, .cons e.symm w, ?_⟩
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hv
    exact miss z hz
  let X := univ.filter fun v => v ∈ A.left ∨ (L v ∧ v ∉ B.right)
  let Y := univ.filter fun v => v ∈ B.right ∨ (v ∉ S ∧ ¬ L v ∧ v ∉ A.left)
  have xl : A.left ⊆ X := fun _ h => mem_filter.mpr ⟨mem_univ _, .inl h⟩
  have yr : B.right ⊆ Y := fun _ h => mem_filter.mpr ⟨mem_univ _, .inl h⟩
  have xl' : X ⊆ B.left := by
    intro v hv
    rcases (mem_filter.mp hv).2 with h | ⟨h, r⟩
    · exact ab.1 h
    by_contra miss
    exact target v (mem_middle.mpr ⟨miss, r⟩) h
  have yr' : Y ⊆ A.right := by
    intro v hv
    rcases (mem_filter.mp hv).2 with h | ⟨s, h, l⟩
    · exact ab.2 h
    by_contra miss
    exact h (source v (mem_middle.mpr ⟨l, miss⟩) s)
  have disjoint : ∀ ⦃v⦄, v ∈ X → v ∉ Y := by
    intro v hx hy
    rcases (mem_filter.mp hx).2 with l | ⟨h, r⟩
    · exact A.apart l (yr' hy)
    rcases (mem_filter.mp hy).2 with h' | h'
    · exact r h'
    exact h'.2.1 h
  have no : ∀ ⦃u v⦄, u ∈ X → v ∈ Y → ¬ G.Adj u v := by
    intro u v hu hv e
    rcases (mem_filter.mp hu).2 with l | h
    · exact A.no_edge l (yr' hv) e
    rcases (mem_filter.mp hv).2 with r | k
    · exact B.no_edge (xl' hu) r e
    exact k.2.1 (step h.1 k.1 e)
  let D : Cut G := ⟨X, Y, disjoint, no⟩
  refine ⟨D, ⟨xl, yr'⟩, ⟨xl', yr⟩, card_le_card ?_⟩
  intro v hv
  obtain ⟨hx, hy⟩ := mem_middle.mp hv
  by_contra hs
  by_cases h : L v
  · exact hx (mem_filter.mpr ⟨mem_univ _, .inr ⟨h, fun hr => hy (yr hr)⟩⟩)
  exact hy (mem_filter.mpr ⟨mem_univ _, .inr ⟨hs, h, fun hl => hx (xl hl)⟩⟩)

end Cut

/-- Keep the simple path itself, so that later we can contract
successive intervals between marked vertices. -/
structure Track (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  path : walk.IsPath

def Track.vertices (P : Track G) : Set V := {x | x ∈ P.walk.support}

/-- A linkage consists of vertex-disjoint paths, including their ends. -/
structure Linkage (G : SimpleGraph V) (p : ℕ) where
  track : Fin p → Track G
  separate : ∀ i j, i ≠ j → Disjoint (track i).vertices (track j).vertices

def Linkage.Meets (P : Linkage G p) (A : Cut G) : Prop :=
  ∀ j, ∃ v ∈ (P.track j).vertices, v ∈ A.middle

/-- Apply the vertex version of Menger's theorem to the end bags.
Either there is a cut of smaller order, or each bag of the sequence
is hit by p disjoint paths. End bags may overlap. -/
theorem link_or_lower (C : Cuts G b p (n + 1)) :
    (∃ P : Linkage G p, ∀ i, P.Meets (C.cut i)) ∨
    ∃ D : Cut G, (C.cut 0).Before D ∧ D.Before (C.cut (Fin.last n)) ∧ D.middle.card < p := by
  let A := C.cut 0
  let B := C.cut (Fin.last n)
  by_cases small : ∃ S : Finset V, G.IsABSeparator A.middle B.middle S ∧ S.card < p
  · obtain ⟨S, sep, few⟩ := small
    obtain ⟨D, l, r, size⟩ := Cut.between (C.before (Fin.zero_le _)) sep
    exact .inr ⟨D, l, r, size.trans_lt few⟩
  have enough (S : Finset V) (sep : G.IsABSeparator A.middle B.middle S) : p ≤ S.card :=
    le_of_not_gt fun h => small ⟨S, sep, h⟩
  have paths : Nonempty (G.ABConnector A.middle B.middle p) := by
    by_cases h : p = 0
    · rw [h]; exact abConnector_zero _ _ _
    exact exists_ABConnector_of_separator_lower_bound G _ _ p h enough
  obtain ⟨W⟩ := paths
  let P : Linkage G p :=
    ⟨fun i => ⟨W.src i, W.dst i, W.walk i, W.isPath i⟩,
      fun i j h => Set.disjoint_left.mpr fun x hx hy => W.disjoint i j h x hx hy⟩
  refine .inl ⟨P, fun i j => ?_⟩
  have left := C.before (Fin.zero_le i)
  have right := C.before (Fin.le_last i)
  have hs : W.src j ∉ (C.cut i).right := fun h =>
    (Cut.mem_middle.mp (W.src_mem j)).2 (left.2 h)
  have hd : W.dst j ∉ (C.cut i).left := fun h =>
    (Cut.mem_middle.mp (W.dst_mem j)).1 (right.1 h)
  exact (C.cut i).hit (W.walk j) hs hd

end Islands
end SimpleGraph.Contacts
