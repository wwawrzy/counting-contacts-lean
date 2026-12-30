/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.FoldedGrid

/-!
# Counting degrees on the folded grid

All six directions remain distinct except at fixed points, where opposite
directions are identified. Four fixed points give the sphere size equation
and the desired degree distribution.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Directions

variable {A : Type*} [AddCommGroup A] (D : Directions A) (F : Fold A V) [Fintype V]

theorem neighbourhood (v : A) :
    nbr (D.graph F) (F.p v) = univ.image (D.atDir F v) := by
  ext w
  simp [D.neighbours F v]

theorem degree_six {v : A} (h : v ≠ -v) :
    (nbr (D.graph F) (F.p v)).card = 6 := by
  have inj : Function.Injective (D.atDir F v) := fun _ _ e =>
    (D.collision F e).elim id (fun hz => (h hz.2).elim)
  rw [D.neighbourhood, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem degree_three {v : A} (h : v = -v) :
    (nbr (D.graph F) (F.p v)).card = 3 := by
  let J : Finset (Fin 6) := {0, 1, 2}
  have cover : ∀ i, i ∈ J ∨ ∃ j ∈ J, i = j + 3 := by unfold J; decide
  have ne : ∀ i ∈ J, ∀ j ∈ J, i ≠ j + 3 := by unfold J; decide
  have sub : univ.image (D.atDir F v) = J.image (D.atDir F v) := by
    refine Subset.antisymm ?_ (image_mono _ (subset_univ _))
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    rcases cover i with hi | ⟨j,hj,rfl⟩
    · exact mem_image_of_mem _ hi
    · rw [D.at_fixed F h]
      exact mem_image_of_mem _ hj
  have inj : Set.InjOn (D.atDir F v) J := fun i hi j hj e =>
    (D.collision F e).elim id (fun hz => (ne i hi j hj hz.1).elim)
  rw [D.neighbourhood, sub, card_image_of_injOn inj]
  unfold J
  decide

variable [Fintype A]

theorem low {x : V} (h : x ∈ F.tips) : (nbr (D.graph F) x).card = 3 := by
  obtain ⟨v,rfl⟩ := F.onto x
  exact D.degree_three F ((F.mem_tips v).mp h)

theorem high {x : V} (h : x ∉ F.tips) : (nbr (D.graph F) x).card = 6 := by
  obtain ⟨v,rfl⟩ := F.onto x
  exact D.degree_six F (mt (F.mem_tips v).mpr h)

theorem size (hf : (Fold.fixed A).card = 4) :
    (∑ x, (nbr (D.graph F) x).card) + 12 = 6 * Fintype.card V := by
  have hh := F.tips_card.trans hf
  have ht := card_add_card_compl F.tips
  rw [← sum_add_sum_compl F.tips,
    sum_congr rfl (g := fun _ => 3) (fun _ hx => D.low F hx),
    sum_congr rfl (g := fun _ => 6) (fun _ hx => D.high F (mem_compl.mp hx)),
    sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  omega

def sphere (hf : (Fold.fixed A).card = 4) : Sphere (D.graph F) where
  next := D.step F
  first := D.first F
  second h := (D.face_rule F h).1
  face h := (D.face_rule F h).2
  around := D.around F
  connected := D.connected F
  size := D.size F hf

theorem distribution (hf : (Fold.fixed A).card = 4) {s : ℕ}
    (hc : Fintype.card A = 2 * s + 4) : ThreeSix (D.graph F) s := by
  have h := F.tips_card.trans hf
  have := F.card
  refine ⟨F.tipsᶜ, by omega, by rwa [compl_compl], ?_, ?_⟩
  · exact fun _ hx => D.high F (mem_compl.mp hx)
  · exact fun _ hx => D.low F (by simpa using hx)

end Directions

end SimpleGraph.Contacts
