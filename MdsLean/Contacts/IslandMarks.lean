/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandLinkage

/-!
# Finding many vertices adjacent to the same paths

Use four cuts at a time. Two distinct outside neighbors on the same
path would force the marked vertex to persist in every separator,
although it lies in an open gap. Thus t outside neighbors give t
different paths. The pigeonhole principle gives many marks adjacent
to the same t paths.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p q b n m k t : ℕ}

namespace LinkedCuts

variable (C : LinkedCuts G b q n) {i j r l : Fin n}

/-- Each separator meets a given path only at its designated vertex. -/
theorem unique_on (a : Fin q) (i : Fin n) (h : x ∈ (C.paths.track a).vertices)
    (mid : x ∈ (C.row.cut i).middle) : C.meet a i = x := by
  obtain ⟨d, eq⟩ := C.covers i x mid
  have ad : a = d := by
    by_contra ne
    exact Set.disjoint_left.mp (C.paths.separate a d ne) h (eq ▸ C.on_path d i)
  exact ad.symm ▸ eq

/-- Two occurrences on the same path force that coordinate to be fixed.
Consequently any vertex in two different separators is in all of them. -/
theorem persistent (ne : j ≠ r) (hj : x ∈ (C.row.cut j).middle)
    (hr : x ∈ (C.row.cut r).middle) (i : Fin n) : x ∈ (C.row.cut i).middle := by
  obtain ⟨a, h⟩ := C.covers j x hj
  have path : x ∈ (C.paths.track a).vertices := h ▸ C.on_path a j
  have g := C.unique_on a r path hr
  rcases C.regular a with fixed | moving
  · rw [← h, fixed j i]
    exact C.on_cut a i
  exact (ne (moving (h.trans g.symm))).elim

/-- A common neighbor of two distinct meeting vertices on one path
belongs to every separator strictly between their cuts. -/
theorem between_neighbors (a : Fin q) (moving : Function.Injective (C.meet a))
    (ij : i < j) (jl : j < l) (e : G.Adj x (C.meet a i)) (f : G.Adj x (C.meet a l)) :
    x ∈ (C.row.cut j).middle := by
  have left := (C.row.before ij.le).move_left (C.on_cut a i) fun h =>
    ij.ne (moving (C.unique_on a j (C.on_path a i) h).symm)
  have right := (C.row.before jl.le).move_right (C.on_cut a l) fun h =>
    jl.ne (moving (C.unique_on a j (C.on_path a l) h))
  exact Cut.mem_middle.mpr
    ⟨fun h => (C.row.cut j).no_edge h right f, fun h => (C.row.cut j).no_edge left h e.symm⟩

/-- We use four cuts per block. A vertex in the open gap cannot
see distinct vertices of the same path on its two boundaries. -/
theorem one_per_path (a : Fin q) (ij : i < j) (jr : j < r) (rl : r < l)
    (hx : x ∈ (C.row.cut i).right)
    (e : G.Adj x (C.meet a i)) (f : G.Adj x (C.meet a l)) : C.meet a i = C.meet a l := by
  rcases C.regular a with fixed | moving
  · exact fixed i l
  have hj := C.between_neighbors a moving ij (jr.trans rl) e f
  have hr := C.between_neighbors a moving (ij.trans jr) rl e f
  exact ((Cut.mem_middle.mp (C.persistent jr.ne hj hr i)).2 hx).elim

end LinkedCuts

/-- Paths that have a neighbor of x. The vertex x itself may lie on
one of them. -/
def touches (P : Linkage G q) (x : V) :=
  univ.filter fun a => ∃ y ∈ (P.track a).vertices, G.Adj x y

theorem mem_touches {P : Linkage G q} {a : Fin q} :
    a ∈ touches P x ↔ ∃ y ∈ (P.track a).vertices, G.Adj x y := by
  simp [touches]

namespace LinkedCuts

variable (C : LinkedCuts G b q n) {i j r l : Fin n}

/-- Count the neighbors outside a gap by the paths they meet.
For each path, take the left meeting vertex if adjacent, and the
right one otherwise. This accounts for every outside neighbor. -/
theorem count_paths (ij : i < j) (jr : j < r) (rl : r < l)
    (hx : x ∈ (C.row.cut i).right ∩ (C.row.cut l).left) :
    (nbr G x \ ((C.row.cut i).right ∩ (C.row.cut l).left)).card ≤
      (touches C.paths x).card := by
  obtain ⟨hr, hl⟩ := mem_inter.mp hx
  let z (a : Fin q) := if G.Adj x (C.meet a i) then C.meet a i else C.meet a l
  refine le_trans (card_le_card ?_) (card_image_le (s := touches C.paths x) (f := z))
  intro y hy
  obtain ⟨hyx, out⟩ := mem_sdiff.mp hy
  have e := mem_nbr.mp hyx
  by_cases side : y ∈ (C.row.cut i).right
  · have miss : y ∉ (C.row.cut l).left := fun h => out (mem_inter.mpr ⟨side, h⟩)
    have mid : y ∈ (C.row.cut l).middle :=
      Cut.mem_middle.mpr ⟨miss, fun h => (C.row.cut l).no_edge hl h e⟩
    obtain ⟨a, rfl⟩ := C.covers l y mid
    refine mem_image.mpr ⟨a, mem_touches.mpr ⟨_, C.on_path a l, e⟩, ?_⟩
    unfold z
    split
    · exact C.one_per_path a ij jr rl hr (by assumption) e
    · rfl
  obtain ⟨a, rfl⟩ := C.covers i y ((C.row.cut i).adjacent_middle e hr side)
  exact mem_image.mpr ⟨a, mem_touches.mpr ⟨_, C.on_path a i, e⟩, if_pos e⟩

/-- Failure to find a small island marks a vertex seeing at least
t different paths in each of the disjoint gaps. -/
theorem mark (none : ¬ HasIsland G t b)
    (ij : i < j) (jr : j < r) (rl : r < l) :
    ∃ x ∈ (C.row.cut i).right ∩ (C.row.cut l).left, t ≤ (touches C.paths x).card := by
  have gap := C.row.gap ((ij.trans jr).trans rl)
  have size := (card_le_card (inter_subset_left :
    (C.row.cut i).right ∩ (C.row.cut l).left ⊆ _)).trans (C.row.small i)
  obtain ⟨x, hx, many⟩ := witness none gap size
  exact ⟨x, hx, many.trans (C.count_paths ij jr rl hx)⟩

end LinkedCuts

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q b m k t : ℕ}

namespace LinkedCuts

/-- Use disjoint blocks of four cuts, so the resulting marks are
distinct even when many of the separators have vertices in common. -/
theorem marks (C : LinkedCuts G b q (k * 4)) (none : ¬ HasIsland G t b) :
    ∃ S : Finset V, S.card = k ∧ ∀ x ∈ S, t ≤ (touches C.paths x).card := by
  let f (i : Fin k) (j : Fin 4) := finProdFinEquiv (i, j)
  have one (i : Fin k) : ∃ x ∈ (C.row.cut (f i 0)).right ∩ (C.row.cut (f i 3)).left,
      t ≤ (touches C.paths x).card :=
    C.mark none (block_mono i (show (0 : Fin 4) < 1 by decide))
      (block_mono i (show (1 : Fin 4) < 2 by decide))
      (block_mono i (show (2 : Fin 4) < 3 by decide))
  choose v gap many using one
  have diff (i j) (h : i < j) : v i ≠ v j := by
    have order := C.row.before (block_before h (3 : Fin 4) 0).le
    have left := order.1 (mem_inter.mp (gap i)).2
    exact fun eq => (C.row.cut (f j 0)).apart left (eq.symm ▸ (mem_inter.mp (gap j)).1)
  have inj : Function.Injective v := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (diff i j h e).elim
    · exact h
    exact (diff j i h e.symm).elim
  refine ⟨univ.image v, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin], ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact many i

end LinkedCuts

/-- Only 2^q sets of paths are possible. Keep marks that see the same
t paths, and label these paths by the indices in Fin t. -/
theorem common_paths {P : Linkage G q} {S : Finset V}
    (size : 2 ^ q * m < S.card) (many : ∀ x ∈ S, t ≤ (touches P x).card) :
    ∃ (T : Finset V) (a : Fin t → Fin q), m < T.card ∧ Function.Injective a ∧
      ∀ x ∈ T, ∀ i, ∃ y ∈ (P.track (a i)).vertices, G.Adj x y := by
  have maps (x) (_ : x ∈ S) : touches P x ∈ (univ : Finset (Fin q)).powerset :=
    mem_powerset.mpr (subset_univ _)
  have big : (univ : Finset (Fin q)).powerset.card * m < S.card := by
    simpa [card_powerset] using size
  obtain ⟨K, _, hK⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hK)
  obtain ⟨hxS, eq⟩ := mem_filter.mp hx
  have count : t ≤ K.card := eq ▸ many x hxS
  obtain ⟨a, inj, mem⟩ := select count
  refine ⟨_, a, hK, inj, ?_⟩
  intro v hv i
  apply mem_touches.mp
  rw [(mem_filter.mp hv).2]
  exact mem i

end Islands
end SimpleGraph.Contacts
