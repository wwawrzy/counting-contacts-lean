/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Disk

/-!
# Identifying two disk boundaries in reverse cyclic order

The maps into the glued vertex set are injective on each side. Their
only coincidences are on the matching rims. The definitions and lemmas
are symmetric under exchanging the two disks.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}
  {A : Disk T} {B : Disk U} {f : V → Z} {g : W → Z} {i j : V} {u v : W} {s t : Z}

/-- The two injections and their common boundary. -/
structure Seam (A : Disk T) (B : Disk U) (f : V → Z) (g : W → Z) : Prop where
  left : Function.Injective f
  right : Function.Injective g
  cover : ∀ s, (∃ i, f i = s) ∨ ∃ u, g u = s
  domain : ∀ i, i ∈ A.rim ↔ ∃ u, f i = g u
  range : ∀ u, u ∈ B.rim ↔ ∃ i, g u = f i
  turn : ∀ {i u}, f i = g u → f (A.fw i) = g (B.bw u)
  back : ∀ {i u}, f i = g u → f (A.bw i) = g (B.fw u)

namespace Seam

variable (H : Seam A B f g)

theorem swap (H : Seam A B f g) : Seam B A g f where
  left := H.right
  right := H.left
  cover s := (H.cover s).symm
  domain := H.range
  range := H.domain
  turn h := (H.back h.symm).symm
  back h := (H.turn h.symm).symm

include H

theorem on_left (h : f i = g u) : i ∈ A.rim := (H.domain i).mpr ⟨_,h⟩
theorem on_right (h : f i = g u) : u ∈ B.rim := H.swap.on_left h.symm

theorem opposite (hi : f i = g u) (hj : f j = g v) (he : T.Adj i j) :
    U.Adj u v ∧ (A.side i j ↔ ¬ B.side u v) := by
  have ha := H.on_left hi
  have hb := H.on_right hi
  rcases A.chordless ha (H.on_left hj) he with rfl | rfl
  · have hh := H.right (hj.symm.trans (H.turn hi))
    subst v
    exact ⟨B.bw_adj hb,iff_of_true ⟨ha,rfl⟩ (fun h => B.diff hb h.2.symm)⟩
  · have hh := H.right (hj.symm.trans (H.back hi))
    subst v
    exact ⟨B.fw_adj hb,iff_of_false (fun h => A.diff ha h.2.symm) (fun h => h ⟨hb,rfl⟩)⟩

theorem rims : A.rim.image f = B.rim.image g := by
  ext s
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨u,hu⟩ := (H.domain i).mp hi
    exact ⟨u,H.on_right hu,hu.symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,hi⟩ := (H.range u).mp hu
    exact ⟨i,H.on_left hi.symm,hi.symm⟩

theorem length_eq : A.rim.card = B.rim.card := by
  rw [← card_image_of_injective _ H.left,H.rims,card_image_of_injective _ H.right]

variable [Fintype Z]

theorem union_all : univ.image f ∪ univ.image g = univ := by
  ext s
  simpa using H.cover s

omit [Fintype Z] in
theorem shared : univ.image f ∩ univ.image g = A.rim.image f := by
  ext s
  constructor
  · intro hs
    obtain ⟨hi,hu⟩ := mem_inter.mp hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨u,_,hu⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨i,H.on_left hu.symm,rfl⟩
  · intro hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨u,hu⟩ := (H.domain i).mp hi
    exact mem_inter.mpr ⟨mem_image_of_mem f (mem_univ i),mem_image.mpr ⟨u,mem_univ _,hu.symm⟩⟩

theorem size : Fintype.card Z + A.rim.card = Fintype.card V + Fintype.card W := by
  have hh := card_union_add_card_inter (univ.image f) (univ.image g)
  rw [H.union_all,H.shared,card_image_of_injective _ H.left,card_image_of_injective _ H.left,
    card_image_of_injective _ H.right,card_univ,card_univ,card_univ] at hh
  exact hh

end Seam

end SimpleGraph.Contacts
