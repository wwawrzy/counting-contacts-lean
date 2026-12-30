/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Arcs

/-!
# The inherited partition and its contacts

Restrict to the retained vertices X. Remove unused labels, keep precisely the
same internal contacts and apply Lemma 2.1 to the induced graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {G : SimpleGraph V} {f : V → C} {X : Finset V}

/-- Restrict the label map to the vertices of X and the parts they meet. -/
def labels (f : V → C) (X : Finset V) (x : X) : X.image f :=
  ⟨f x.val, mem_image_of_mem _ x.property⟩

theorem Separate.same_in (s : Separate f X) {x y : V} (hx : x ∈ X)
    (he : f y = f x) : y ∈ X := by
  by_contra hn
  exact hn ((s _ hn _ he).symm ▸ hx)

/-- Removing the isolated labels outside X leaves all other parts connected. -/
theorem Separate.induce (s : Separate f X) (P : Parts G f) :
    Parts (G.induce (X : Set V)) (labels f X) := by
  apply parts_of_propagate
  · intro c
    obtain ⟨x, hx, he⟩ := mem_image.mp c.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  intro p x y he hx step
  let pred := fun u => ∃ hu : u ∈ X, p ⟨u, hu⟩
  have hh : f x.val = f y.val := congrArg Subtype.val he
  have hy : pred y.val := by
    refine P.propagate (p := pred) hh ⟨x.property, hx⟩ ?_
    rintro u v huv hadj ⟨hu, hpu⟩
    have hv := s.same_in hu huv.symm
    exact ⟨hv, step ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.ext huv) hadj hpu⟩
  exact hy.choose_spec

theorem kept_restrict (G : SimpleGraph V) (f : V → C) (X : Finset V) (x : X) :
    k (G.induce (X : Set V)) (labels f X) x = kept G f X x.val := by
  let U := foreign (G.induce (X : Set V)) (labels f X) x
  have he : U.image Subtype.val = (other G f X x.val).image f := by
    ext c
    constructor
    · intro hc
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
      obtain ⟨hn, y, he, rfl⟩ := mem_foreign.mp hb
      exact mem_image.mpr ⟨y.val,
        mem_other.mpr ⟨⟨y.property, he⟩, fun h => hn (Subtype.ext h)⟩, rfl⟩
    · intro hc
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      obtain ⟨⟨h, he⟩, hn⟩ := mem_other.mp hy
      let z : X := ⟨y, h⟩
      exact mem_image.mpr ⟨labels f X z, mem_foreign.mpr
        ⟨fun e => hn (congrArg Subtype.val e), z, he, rfl⟩, rfl⟩
  unfold kept
  rw [← he, card_image_of_injective _ Subtype.val_injective]
  rfl

/-- K ≤ 2a + 4h − 12, where a is the size of X and h its number of labels. -/
theorem kept_bound (P : Parts G f) (s : Separate f X) {T : SimpleGraph X}
    (ht : Completion (G.induce (X : Set V)) T) :
    (∑ x ∈ X, kept G f X x) + 12 ≤ 2 * X.card + 4 * (X.image f).card := by
  have h := forest_bound (s.induce P) ht
  simp_rw [kept_restrict] at h
  rw [sum_finset_coe, Fintype.card_coe] at h
  rw [← Fintype.card_coe X]
  exact h

variable [Fintype V] [Fintype C]

/-- Every part missed by X accounts for exactly one vertex of Y. -/
theorem Separate.card_eq (s : Separate f X) (P : Parts G f) :
    (X.image f).card + Xᶜ.card = Fintype.card C := by
  have e : X.image f ∪ Xᶜ.image f = univ := by
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨v, rfl⟩ := P.onto c
    by_cases h : v ∈ X
    · exact mem_union_left _ (mem_image_of_mem f h)
    · exact mem_union_right _ (mem_image_of_mem f (mem_compl.mpr h))
  have hd : Disjoint (X.image f) (Xᶜ.image f) := by
    apply Finset.disjoint_left.mpr
    intro c hx hy
    obtain ⟨x, hxX, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hy
    exact (mem_compl.mp hy) (s.same_in hxX he)
  have hi : Set.InjOn f (↑(Xᶜ) : Set V) :=
    fun y hy z _ he => s y (mem_compl.mp hy) z he
  have hc := congrArg Finset.card e
  rw [card_union_of_disjoint hd, card_image_of_injOn hi, card_univ] at hc
  exact hc

end SimpleGraph.Contacts
