/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.TorusSteps
import MdsLean.Contacts.Triangle

/-!
# The (3,6) triangulation theorem

This gives the existence half of the statement cited from Grünbaum and
Motzkin, by an explicit construction. The other half was proved by transport
of weights and the tree complementary to a primal spanning tree.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

theorem threeSix_zero : HasThreeSix 0 := by
  obtain ⟨W, _, U, B, hc, _, _⟩ := stacked (by decide : 3 ≤ 4)
  refine ⟨W, inferInstance, U, ⟨B.S⟩, ∅, card_empty, by simp [hc], by simp, ?_⟩
  intro i _
  have := B.S.min_three hc.ge i
  have hh := k_le_labels U id i
  rw [k_id] at hh
  omega

theorem threeSix_large {m : ℕ} (hm : 3 ≤ m) : HasThreeSix (2 * m - 2) := by
  letI : NeZero (2 * m) := ⟨by omega⟩
  let D := Torus.directions hm
  obtain ⟨W, _, ⟨F⟩⟩ := Fold.exists_fold (Torus.Group m)
  have hc : Fintype.card (Torus.Group m) = 2 * (2 * m - 2) + 4 := by
    unfold Torus.Group
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    omega
  have hf := Torus.fixed_count hm
  exact ⟨W, inferInstance, _, ⟨D.sphere F hf⟩, D.distribution F hf hc⟩

theorem threeSix_sufficient {s : ℕ} (h : Even s) (ne : s ≠ 2) : HasThreeSix s := by
  obtain ⟨k, hk⟩ := h
  by_cases hz : s = 0
  · rw [hz]; exact threeSix_zero
  have hs : s = 2 * (k + 1) - 2 := by omega
  rw [hs]
  exact threeSix_large (by omega)

/-- The theorem of Grünbaum and Motzkin that gives the value in (1) for r = 6. -/
theorem threeSix_iff (s : ℕ) : HasThreeSix s ↔ Even s ∧ s ≠ 2 :=
  ⟨threeSix_necessary, fun h => threeSix_sufficient h.1 h.2⟩

end SimpleGraph.Contacts
