/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Internal

/-!
# After Lemma 2.2. The retained set in the new graph

The vertex set may change during the reduction. We identify X with its
image Z. Its complement consists of singleton parts. Thus the labels on
Z partition H[Z] into q − |Zᶜ| parts. We write k_H(X) and
the number of cut edges as ordinary sums and as `arcs H Z Zᶜ`.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V W C : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {f : V → C} {g : W → C} {X : Finset V} {Z : Finset W}

/-- The consequences of Lemma 2.2 that are used for each choice of X. -/
structure Retained (G : SimpleGraph V) (f : V → C) (X : Finset V)
    (H : SimpleGraph W) (g : W → C) (Z : Finset W) : Prop where
  size : Z.card = X.card
  separate : Separate g Z
  outside : ∀ y ∉ Z, 2 ≤ k H g y
  total : (∑ x ∈ X, k G f x) ≤ ∑ z ∈ Z, k H g z
  threshold : ∀ r, (∀ x ∈ X, r ≤ k G f x) → ∀ z ∈ Z, r ≤ k H g z

theorem retained {j : X → W} (hj : Function.Injective j)
    (hk : ∀ x : X, k G f x ≤ k H g (j x))
    (hb : ∀ y, y ∉ Set.range j → (∀ z, g z = g y → z = y) ∧ 2 ≤ k H g y) :
    Retained G f X H g (univ.image j) := by
  have rest (y : W) (hy : y ∉ univ.image j) :=
    hb y fun ⟨x, e⟩ => hy (e ▸ mem_image_of_mem j (mem_univ x))
  refine ⟨?_, fun y hy z e => ((rest y hy).1 z e.symm).symm, fun y hy => (rest y hy).2, ?_, ?_⟩
  · rw [card_image_of_injective _ hj, card_univ, Fintype.card_coe]
  · rw [← sum_coe_sort X, sum_image hj.injOn]
    exact sum_le_sum fun x _ => hk x
  intro r high z hz
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  exact (high _ x.property).trans (hk x)

/-- The q − |Y| labels still present in X give a connected partition of H[X]. -/
theorem Separate.partition [Fintype C] (sep : Separate f X) (P : Parts G f) :
    Parts (G.induce (X : Set V)) (labels f X) ∧ (X.image f).card = Fintype.card C - Xᶜ.card := by
  have count := sep.card_eq P
  exact ⟨sep.induce P, by omega⟩

end SimpleGraph.Contacts
