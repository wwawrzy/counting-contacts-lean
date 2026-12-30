/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Triangle

/-!
# Relabelling, subgraphs, and adding a leaf

A planar embedding pulls back along an injective homomorphism. Use a
face incident with a prescribed vertex to add a leaf. The small orders
are covered separately by a triangle.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] [Fintype C] {G : SimpleGraph V} {H : SimpleGraph C}

theorem Plane.pull (h : Plane H) (e : V ≃ C)
    (he : ∀ ⦃i j⦄, G.Adj i j → H.Adj (e i) (e j)) : Plane G := by
  intro hn
  obtain ⟨U, hu, ⟨S⟩⟩ := h (by rwa [← Fintype.card_congr e])
  refine ⟨_, ?_, ⟨S.rename e.symm.bijective⟩⟩
  intro i j hij
  exact ⟨hij.ne, e i, e j, e.symm_apply_apply i, e.symm_apply_apply j, hu (he hij)⟩

theorem Plane.embed (h : Plane H) {f : V → C} (hf : Function.Injective f)
    (he : ∀ ⦃i j⦄, G.Adj i j → H.Adj (f i) (f j)) : Plane G := by
  let B := univ.image f
  let g : V → B := fun i => ⟨f i, mem_image_of_mem f (mem_univ _)⟩
  have hh : Function.Bijective g := by
    refine ⟨fun i j e => hf (congrArg Subtype.val e), ?_⟩
    intro w
    obtain ⟨i, _, hi⟩ := mem_image.mp w.property
    exact ⟨i, Subtype.ext hi⟩
  exact (h.induced B).pull (Equiv.ofBijective g hh) (fun _ _ hij => he hij)

theorem plane_small (G : SimpleGraph V) (hn : Fintype.card V ≤ 3) : Plane G := by
  intro h
  let e : V ≃ Fin 3 := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  exact (triangle.plane.pull e (G := G) (fun _ _ he => e.injective.ne he.ne)) h

/-- Adding a leaf is valid also at a vertex of an initially disconnected graph. -/
theorem Plane.leaf (h : Plane G) (i : V) : Plane (fan G {i}) := by
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨T, ht, ⟨S⟩⟩ := h hn
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j,hj⟩ := S.connected.exists_adj_of_nontrivial i
    exact (S.add_neighbours hj (A := {i}) (by simp)).mono (fan_mono ht (Subset.refl _))
  · exact plane_small _ (by rw [Fintype.card_option]; omega)

end SimpleGraph.Contacts
