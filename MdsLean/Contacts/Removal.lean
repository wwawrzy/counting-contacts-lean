/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Pieces
import MdsLean.Contacts.Counting
import MdsLean.SimpleGraph.Minor.Defs

/-!
# Removing one vertex

A vertex which is not alone in its part is contracted into a neighbour in
the same part. A singleton part is deleted. In both cases we compare the
contacts of every remaining vertex.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*} {G : SimpleGraph V} {f : V → C} {v y : V}

/-- All vertices other than v. -/
abbrev Others (v : V) := {x : V // x ≠ v}

/-- The graph without the vertex v. -/
def dropVertex (G : SimpleGraph V) (v : V) : SimpleGraph (Others v) := G.comap Subtype.val

@[simp] theorem dropVertex_adj {a b : Others v} : (dropVertex G v).Adj a b ↔ G.Adj a.val b.val := Iff.rfl

theorem dropVertex_minor (G : SimpleGraph V) (v : V) : (dropVertex G v).IsMinor G := by
  refine ⟨⟨fun i => {i.val}, fun i => ⟨i.val, rfl⟩, ?_, ?_, ?_⟩⟩
  · intro i j hne
    exact Set.disjoint_singleton.mpr fun e => hne (Subtype.ext e)
  · intro i
    exact { preconnected := fun a b => by
              rw [show a = b from Subtype.ext (a.property.trans b.property.symm)]
            nonempty := ⟨⟨i.val, rfl⟩⟩ }
  · intro i j he
    exact ⟨i.val, rfl, j.val, rfl, he⟩

/-- Send v to y and fix all other vertices. -/
def into (h : y ≠ v) (x : V) : Others v := if e : x = v then ⟨y, h⟩ else ⟨x, e⟩

theorem into_self (h : y ≠ v) : into h v = ⟨y, h⟩ := dif_pos rfl

theorem into_rest (h : y ≠ v) (x : Others v) : into h x.val = x := dif_neg x.property

/-- The two vertices of the contracted edge form one branch set. -/
theorem into_parts (he : G.Adj v y) : Parts G (into he.ne.symm) := by
  apply parts_of_propagate (fun x => ⟨x.val, into_rest _ x⟩)
  intro p a b hab ha step
  by_cases h1 : a = v <;> by_cases h2 : b = v
  · exact h2 ▸ h1 ▸ ha
  · subst h1
    have hb : b = y := by
      rw [into_self, into, dif_neg h2] at hab
      exact (congrArg Subtype.val hab).symm
    subst hb
    exact step _ _ (by rw [into_self, into, dif_neg h2]) he ha
  · subst h2
    have hb : a = y := by
      rw [into_self, into, dif_neg h1] at hab
      exact congrArg Subtype.val hab
    subst hb
    exact step _ _ (by rw [into_self, into, dif_neg h1]) he.symm ha
  · rw [into, into, dif_neg h1, dif_neg h2] at hab
    have e : a = b := congrArg Subtype.val hab
    exact e ▸ ha

/-- Labels other than the one of v. -/
def restLabel (h : ∀ x, f x = f v → x = v) (x : Others v) : {c : C // c ≠ f v} :=
  ⟨f x.val, fun e => x.property (h _ e)⟩

variable [Fintype V]

theorem sum_rest (v : V) (g : V → ℕ) : (∑ x : Others v, g x.val) + g v = ∑ x, g x := by
  rw [← Finset.sum_subtype (univ.erase v) (by simp) g]
  exact Finset.sum_erase_add _ _ (mem_univ v)

theorem card_rest (v : V) : Fintype.card (Others v) + 1 = Fintype.card V := by
  have h := sum_rest v (fun _ => 1)
  simpa using h

omit [Fintype V] in
/-- A vertex which is not alone in its part has a neighbour there. -/
theorem Parts.mate (P : Parts G f) (h : ∃ x, f x = f v ∧ x ≠ v) :
    ∃ y, G.Adj v y ∧ f v = f y := by
  by_contra! hn
  obtain ⟨x, hx, hne⟩ := h
  refine hne (P.propagate (p := fun u => u = v) hx.symm rfl ?_)
  rintro a b hab hadj rfl
  exact (hn b hadj hab).elim

/-- A neighbour in the same part does not count as a contact. -/
theorem k_lt_nbr (he : G.Adj v y) (hf : f v = f y) : k G f v + 1 ≤ (nbr G v).card := by
  have sub : foreign G f v ⊆ ((nbr G v).erase y).image f := by
    intro c hc
    obtain ⟨hn, x, hx, rfl⟩ := mem_foreign.mp hc
    exact mem_image_of_mem f (mem_erase.mpr ⟨fun e => hn (e ▸ hf.symm), mem_nbr.mpr hx⟩)
  have h1 := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_nbr.mpr he)] at h1
  have h2 := card_pos.mpr ⟨y, mem_nbr.mpr he⟩
  unfold k
  omega

/-- Contraction inside a part. No other vertex loses a contact. -/
theorem merge_shrink (P : Parts G f) (he : G.Adj v y) (hf : f v = f y) :
    Parts (shrink G (into he.ne.symm)) (fun x : Others v => f x.val) ∧
      ∀ x : Others v, k G f x.val ≤
        k (shrink G (into he.ne.symm)) (fun x : Others v => f x.val) x := by
  have hl (x : V) : f (into he.ne.symm x).val = f x := by
    by_cases h : x = v
    · subst h
      rw [into_self]
      exact hf.symm
    · rw [into, dif_neg h]
  refine ⟨P.shrink (into_parts he).onto hl, fun x => ?_⟩
  have h := card_le_card (foreign_shrink (g := fun x : Others v => f x.val) hl G x.val)
  rwa [into_rest _ x] at h

/-- The graph after this contraction is a minor. -/
theorem merge_step (P : Parts G f) (he : G.Adj v y) (hf : f v = f y) :
    ∃ H : SimpleGraph (Others v), H.IsMinor G ∧ Parts H (fun x : Others v => f x.val) ∧
      ∀ x : Others v, k G f x.val ≤ k H (fun x : Others v => f x.val) x := by
  have Q := into_parts he
  refine ⟨_, ⟨⟨fun i => {x | into he.ne.symm x = i}, fun i => Q.onto i, ?_, ?_, ?_⟩⟩,
    merge_shrink P he hf⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun {x} hi hj =>
      hne ((show into he.ne.symm x = i from hi).symm.trans hj)
  · intro i
    obtain ⟨x, hx⟩ := Q.onto i
    exact { preconnected := Q.conn i, nonempty := ⟨⟨x, hx⟩⟩ }
  · rintro i j ⟨_, a, b, ha, hb, hab⟩
    exact ⟨a, ha, b, hb, hab⟩

/-- Deleting a singleton part. Exactly the neighbours of v lose one contact. -/
theorem delete_step (P : Parts G f) (h : ∀ x, f x = f v → x = v) :
    Parts (dropVertex G v) (restLabel h) ∧
    ∀ x : Others v, k G f x.val ≤ k (dropVertex G v) (restLabel h) x +
      if G.Adj v x.val then 1 else 0 := by
  constructor
  · apply parts_of_propagate
    · intro c
      obtain ⟨x, hx⟩ := P.onto c.val
      have hn : x ≠ v := fun e => c.property (by rw [← hx, e])
      exact ⟨⟨x, hn⟩, Subtype.ext hx⟩
    intro p a b hab ha step
    let q := fun u => ∃ hu : u ≠ v, p ⟨u, hu⟩
    have hh : f a.val = f b.val := congrArg Subtype.val hab
    have hb : q b.val := by
      refine P.propagate (p := q) hh ⟨a.property, ha⟩ ?_
      rintro u w huw hadj ⟨hu, hp⟩
      have hw : w ≠ v := fun e => hu (h u (huw.trans (congrArg f e)))
      exact ⟨hw, step ⟨u, hu⟩ ⟨w, hw⟩ (Subtype.ext huw) hadj hp⟩
    exact hb.choose_spec
  · intro x
    let S := foreign (dropVertex G v) (restLabel h) x
    have sub : foreign G f x.val ⊆ S.image Subtype.val ∪
        if G.Adj v x.val then {f v} else ∅ := by
      intro c hc
      obtain ⟨hn, w, hw, rfl⟩ := mem_foreign.mp hc
      by_cases e : w = v
      · subst e
        exact mem_union_right _ (by rw [if_pos hw.symm]; exact mem_singleton_self _)
      · refine mem_union_left _ (mem_image.mpr ⟨restLabel h ⟨w, e⟩, ?_, rfl⟩)
        exact mem_foreign.mpr ⟨fun hh => hn (congrArg Subtype.val hh), ⟨w, e⟩, hw, rfl⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
    split <;> simp

theorem adjacent_rest (G : SimpleGraph V) (v : V) :
    (∑ x : Others v, if G.Adj v x.val then 1 else 0) = (nbr G v).card := by
  have h := sum_rest v (fun x => if G.Adj v x then 1 else 0)
  simp only [SimpleGraph.irrefl, if_false, add_zero] at h
  rw [h, nbr, card_filter]

/-- Summing the previous comparison over all remaining vertices. -/
theorem delete_sum (P : Parts G f) (h : ∀ x, f x = f v → x = v) :
    (∑ x, k G f x) ≤
      (∑ x, k (dropVertex G v) (restLabel h) x) + 2 * (nbr G v).card := by
  have h1 := sum_le_sum (s := univ) (fun x _ => (delete_step P h).2 x)
  rw [sum_add_distrib, adjacent_rest] at h1
  have h3 := sum_rest v (fun x => k G f x)
  have h4 := k_le_nbr G f v
  omega

omit [Fintype V] in
theorem card_labels [Fintype C] (f : V → C) (v : V) :
    Fintype.card {c : C // c ≠ f v} + 1 = Fintype.card C :=
  card_rest (f v)

end SimpleGraph.Contacts
