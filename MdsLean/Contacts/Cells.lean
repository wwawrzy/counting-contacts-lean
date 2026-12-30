/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Regions

/-!
# Faces of one colour and stars with one contact

Give every monochromatic triangle its three vertices as a label. Group all
triangles around a vertex whose link has a single foreign colour into one
region. All remaining triangles share one exterior label. Only a same-part
edge can separate two regions.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {x y z : V}

/-- All neighbours have the same foreign label. -/
def singleLink (T : SimpleGraph V) (f : V → C) : Finset V :=
  univ.filter fun x => ∃ c, c ≠ f x ∧ ∀ y, T.Adj x y → f y = c

theorem single_ne (hx : x ∈ singleLink T f) (hy : T.Adj x y) : f x ≠ f y := by
  obtain ⟨_, c, hn, h⟩ := mem_filter.mp hx
  exact fun e => hn ((h _ hy).symm.trans e.symm)

theorem single_same (hx : x ∈ singleLink T f) (hy : T.Adj x y) (hz : T.Adj x z) :
    f y = f z := by
  obtain ⟨_, _, _, h⟩ := mem_filter.mp hx
  exact (h _ hy).trans (h _ hz).symm

namespace Sphere

variable (S : Sphere T)

include S in
theorem single_indep (hx : x ∈ singleLink T f) (he : T.Adj x y) :
    y ∉ singleLink T f := by
  intro hy
  exact single_ne hy (S.second he) (single_same hx he (S.first he))

/-- The two kinds of counted regions have disjoint tags. -/
def cell (f : V → C) (x y : V) : Option (V ⊕ Finset V) :=
  let z := S.next x y
  if f x = f y ∧ f y = f z then some (.inr {x, y, z})
  else if x ∈ singleLink T f then some (.inl x)
  else if y ∈ singleLink T f then some (.inl y)
  else if z ∈ singleLink T f then some (.inl z)
  else none

theorem cell_single (hx : x ∈ singleLink T f) (he : T.Adj x y) :
    S.cell f x y = some (.inl x) := by
  simp [cell, hx, single_ne hx he]

theorem cell_turn (f : V → C) (he : T.Adj x y) :
    S.cell f x y = S.cell f y (S.next x y) := by
  unfold cell
  simp only [S.face he]
  have h : (f x = f y ∧ f y = f (S.next x y)) ↔
      (f y = f (S.next x y) ∧ f (S.next x y) = f x) := by
    constructor
    · exact fun h => ⟨h.2, (h.1.trans h.2).symm⟩
    · exact fun h => ⟨(h.1.trans h.2).symm, h.1⟩
  simp only [h]
  split
  · have e : ({x, y, S.next x y} : Finset V) = {y, S.next x y, x} := by
      ext
      simp only [mem_insert, mem_singleton]
      tauto
    rw [e]
  · by_cases hx : x ∈ singleLink T f
    · simp [hx, S.single_indep hx he, S.single_indep hx (S.first he)]
    · simp [hx]

theorem cell_cross (he : T.Adj x y) (hne : f x ≠ f y) :
    S.cell f x y = if x ∈ singleLink T f then some (.inl x) else
      if y ∈ singleLink T f then some (.inl y) else none := by
  have hn : S.next x y ∉ singleLink T f :=
    fun h => hne (single_same h (S.first he).symm (S.second he).symm)
  simp [cell, hne, hn]

theorem cell_wall (he : T.Adj x y) (hc : S.cell f x y ≠ S.cell f y x) : f x = f y := by
  by_contra hn
  apply hc
  rw [S.cell_cross he hn, S.cell_cross he.symm (Ne.symm hn)]
  by_cases hx : x ∈ singleLink T f
  · simp [hx, S.single_indep hx he]
  · simp [hx]

/-- Every exceptional star occurs among the regions. -/
theorem single_present (hn : 4 ≤ Fintype.card V) (hx : x ∈ singleLink T f) :
    some (Sum.inl x) ∈ regions T (S.cell f) := by
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (S.min_three hn x))
  exact mem_regions.mpr ⟨x, y, mem_nbr.mp hy, S.cell_single hx (mem_nbr.mp hy)⟩

end Sphere

theorem single_witness (h : x ∈ singleLink T f) :
    ∃ c, c ≠ f x ∧ ∀ y, T.Adj x y → f y = c :=
  (mem_filter.mp h).2

namespace Sphere

variable (S : Sphere T)

/-- With at most one exceptional star and at least three parts a face outside
the counted regions must exist. Otherwise all edges avoiding a fixed vertex
are internal and all its neighbours have the same label. -/
theorem exterior [Fintype C] (P : Parts T f) (hn : 4 ≤ Fintype.card V)
    (hq : 3 ≤ Fintype.card C) (hb : (singleLink T f).card ≤ 1) :
    none ∈ regions T (S.cell f) := by
  by_contra hn'
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp hb
  have same {u v} (h : T.Adj u v) (hu : u ∉ singleLink T f) (hv : v ∉ singleLink T f) :
      f u = f v := by
    by_contra he
    exact hn' (mem_regions.mpr ⟨u, v, h, by rw [S.cell_cross h he]; simp [hu, hv]⟩)
  have good {u} (h : u ≠ a) : u ∉ singleLink T f := fun hu => h (mem_singleton.mp (ha hu))
  have pick : ∃ c, ∀ v, T.Adj a v → f v = c := by
    by_cases h : a ∈ singleLink T f
    · obtain ⟨c, _, hc⟩ := single_witness h
      exact ⟨c, hc⟩
    · exact ⟨f a, fun v h' => (same h' h (good h'.ne.symm)).symm⟩
  obtain ⟨c, hc⟩ := pick
  have cover (v : V) : v = a ∨ f v = c := by
    have hr := (reachable_iff_reflTransGen a v).mp (S.connected a v)
    induction hr with
    | refl => exact .inl rfl
    | @tail u v _ he ih =>
      by_cases hv : v = a
      · exact .inl hv
      right
      by_cases hu : u = a
      · subst u; exact hc _ he
      · exact (same he (good hu) (good hv)).symm.trans (ih.resolve_left hu)
  have sub : (univ : Finset C) ⊆ {f a, c} := by
    intro d _
    obtain ⟨v, rfl⟩ := P.onto d
    rcases cover v with h | h
    · exact mem_insert.mpr (.inl (congrArg f h))
    · exact mem_insert.mpr (.inr (mem_singleton.mpr h))
  have hh := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_univ, card_singleton] at hh
  omega

end Sphere

end SimpleGraph.Contacts
