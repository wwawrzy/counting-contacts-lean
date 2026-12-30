/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandSizes

/-!
# Long sequences of nested separations

First find nested connected regions, leaving more than one bag
between consecutive sizes. Taking their exact outside neighborhoods
gives nested cuts with nonempty gaps. Every gap has at most as many
vertices as the first region.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- The two open sides of a separation. Its order is the number of
vertices in neither side. -/
structure Cut (G : SimpleGraph V) where
  left : Finset V
  right : Finset V
  apart : ∀ ⦃x⦄, x ∈ left → x ∉ right
  no_edge : ∀ ⦃x y⦄, x ∈ left → y ∈ right → ¬ G.Adj x y

namespace Cut

variable {A B C : Cut G}

def middle (A : Cut G) := (A.left ∪ A.right)ᶜ

theorem mem_middle : x ∈ A.middle ↔ x ∉ A.left ∧ x ∉ A.right := by
  simp [middle]

theorem cases_mem (A : Cut G) (x : V) :
    x ∈ A.left ∨ x ∈ A.middle ∨ x ∈ A.right := by
  rw [mem_middle]
  tauto

theorem adjacent_middle (A : Cut G) (e : G.Adj x y)
    (hx : x ∈ A.right) (hy : y ∉ A.right) : y ∈ A.middle :=
  mem_middle.mpr ⟨fun h => A.no_edge h hx e.symm, hy⟩

/-- Inclusion of the two left sides and reverse inclusion on the right. -/
def Before (A B : Cut G) : Prop := A.left ⊆ B.left ∧ B.right ⊆ A.right

omit [Fintype V] in
theorem Before.refl (A : Cut G) : Before A A := ⟨Subset.rfl, Subset.rfl⟩

omit [Fintype V] in
theorem Before.trans (ab : Before A B) (bc : Before B C) : Before A C :=
  ⟨ab.1.trans bc.1, bc.2.trans ab.2⟩

theorem Before.move_left (h : Before A B) (ha : x ∈ A.middle) (hb : x ∉ B.middle) :
    x ∈ B.left := by
  by_contra miss
  exact hb (mem_middle.mpr ⟨miss, fun k => (mem_middle.mp ha).2 (h.2 k)⟩)

theorem Before.move_right (h : Before A B) (hb : x ∈ B.middle) (ha : x ∉ A.middle) :
    x ∈ A.right := by
  by_contra miss
  exact ha (mem_middle.mpr ⟨fun k => (mem_middle.mp hb).1 (h.1 k), miss⟩)

/-- The separation with R on the right and its exact outside
neighborhood in the middle. -/
def around (G : SimpleGraph V) (R : Finset V) : Cut G where
  left := univ.filter fun x => x ∉ R ∧ ∀ y ∈ R, ¬ G.Adj x y
  right := R
  apart _ h := (mem_filter.mp h).2.1
  no_edge _ _ h k := (mem_filter.mp h).2.2 _ k

theorem around_width {ι : Type} {T : SimpleGraph ι}
    {D : G.TreeDecomposition T} {R : Finset V} {p : ℕ}
    (width : ∀ i, (D.bag i).toFinset.card ≤ p) (h : Region D R) :
    (around G R).middle.card ≤ p := by
  obtain ⟨i, guardI⟩ := h.2.2
  refine le_trans (card_le_card ?_) (width i)
  intro x hx
  obtain ⟨hl, hr⟩ := mem_middle.mp hx
  by_contra miss
  refine hl (mem_filter.mpr ⟨mem_univ _, hr, ?_⟩)
  intro y hy adj
  exact miss (Set.mem_toFinset.mpr (guardI y hy x hr adj.symm))

theorem around_before {R S : Finset V} (h : S ⊆ R) :
    Before (around G R) (around G S) := by
  refine ⟨?_, h⟩
  intro x hx
  obtain ⟨_, hxR, avoid⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, fun k => hxR (h k), fun y hy => avoid y (h hy)⟩

theorem gap {p : ℕ} (width : B.middle.card ≤ p) (size : B.right.card + p < A.right.card) :
    (A.right ∩ B.left).Nonempty := by
  by_contra miss
  have sub : A.right ⊆ B.right ∪ B.middle := by
    intro x hx
    rcases B.cases_mem x with h | h | h
    · exact (miss ⟨x, mem_inter.mpr ⟨hx, h⟩⟩).elim
    · exact mem_union_right _ h
    exact mem_union_left _ h
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end Cut

/-- Nested cuts with nonempty gaps. The bound b applies to the whole
right side, so it also applies to every gap, even if cuts are skipped. -/
structure Cuts (G : SimpleGraph V) [Fintype V] (b p n : ℕ) where
  cut : Fin n → Cut G
  small : ∀ i, (cut i).right.card ≤ b
  width : ∀ i, (cut i).middle.card ≤ p
  before : ∀ {i j}, i ≤ j → (cut i).Before (cut j)
  gap : ∀ {i j}, i < j → ((cut i).right ∩ (cut j).left).Nonempty

variable {b p n m : ℕ}

/-- An increasing subsequence inherits all four conditions. -/
def Cuts.subseq (C : Cuts G b p n) (f : Fin m → Fin n) (hf : StrictMono f) :
    Cuts G b p m where
  cut i := C.cut (f i)
  small i := C.small (f i)
  width i := C.width (f i)
  before h := C.before (hf.monotone h)
  gap h := C.gap (hf h)

variable {V ι : Type} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph ι}
    {D : G.TreeDecomposition T} {R : Finset V} {b p n m t : ℕ}

/-- Budget for n nested regions. Leave a margin of p vertices between
successive sizes to guarantee an actual gap between the separators. -/
def scale (p m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => scale p m n + bound p m (scale p m n) + p

theorem nested_regions (width : ∀ i, (D.bag i).toFinset.card ≤ p)
    (exclude : ¬ (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G)
    (none : ¬ HasIsland G t b)
    (budget : scale p m n ≤ b) (hR : Region D R) (large : scale p m n < R.card) :
    ∃ U : Fin n → Finset V,
      (∀ i, Region D (U i) ∧ U i ⊆ R ∧ (U i).card + p ≤ scale p m n) ∧
      ∀ i j, i < j → U j ⊆ U i ∧ (U j).card + p < (U i).card := by
  induction n generalizing R with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have prev : scale p m n ≤ scale p m (n + 1) := by rw [scale]; omega
    obtain ⟨C, sub, good, size, upper⟩ :=
      find_region width exclude none (prev.trans budget) hR (prev.trans_lt large)
    obtain ⟨U, inside, chain⟩ := ih (prev.trans budget) good size
    let W : Fin (n + 1) → Finset V := Fin.cons C U
    have start : W 0 = C := Fin.cons_zero ..
    have succ (i : Fin n) : W i.succ = U i := Fin.cons_succ ..
    refine ⟨W, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [start]
        exact ⟨good, sub, by rw [scale]; omega⟩
      | succ i =>
        rw [succ]
        obtain ⟨hi, h1, h2⟩ := inside i
        exact ⟨hi, h1.trans sub, h2.trans prev⟩
    intro i j h
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
    | succ j =>
      rw [succ]
      cases i using Fin.cases with
      | zero =>
        rw [start]
        exact ⟨(inside j).2.1, (inside j).2.2.trans_lt size⟩
      | succ i =>
        rw [succ]
        exact chain i j (Fin.succ_lt_succ_iff.mp h)

/-- Without a small island one obtains an arbitrarily prescribed
number of nested cuts inside the chosen size budget. -/
theorem long_sequence [Nonempty V] (ht : 1 ≤ t)
    (width : ∀ i, (D.bag i).toFinset.card ≤ p)
    (exclude : ¬ (completeBipartiteGraph (Fin t) (Fin m)).IsMinor G)
    (none : ¬ HasIsland G t (scale p m n)) :
    Nonempty (Cuts G (scale p m n) p n) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨R, hR, size⟩ := start_region D x none ht
  obtain ⟨U, ok, chain⟩ := nested_regions width exclude none le_rfl hR size
  have hw (i) := Cut.around_width width (ok i).1
  refine ⟨⟨fun i => Cut.around G (U i), fun i => (Nat.le_add_right _ _).trans (ok i).2.2,
    hw, ?_, ?_⟩⟩
  · intro i j h
    rcases h.eq_or_lt with rfl | lt
    · exact Cut.Before.refl _
    exact Cut.around_before (chain i j lt).1
  · intro i j h
    exact Cut.gap (hw j) (chain i j h).2

end Islands
end SimpleGraph.Contacts
