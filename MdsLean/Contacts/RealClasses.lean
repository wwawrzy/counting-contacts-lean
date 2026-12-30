/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import Mathlib.Data.Real.Archimedean
import MdsLean.Contacts.ClassCounting

/-!
# Theorem 1.4 with arbitrary real constants

The integral form already gives a real constant in the last implication.
In the first two implications work with the given real c unchanged.
The two examples have n vertices with exactly s + 1 contacts.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {s n : ℕ}

def RealLinear (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
    F V G → Parts G f → ∀ X : Finset V,
      ((∑ x ∈ X, k G f x : ℕ) : ℝ) ≤ s * (X.card : ℝ) + c * Fintype.card C

def RealFew (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
    F V G → Parts G f → ((heavy G f (s + 1)).card : ℝ) ≤ c * Fintype.card C

/-- Apply the bound to the set of vertices with more than s contacts.
The same real constant works in b). -/
theorem RealLinear.few (h : RealLinear F s) : RealFew F s := by
  obtain ⟨c, limit⟩ := h
  refine ⟨c, fun V C _ _ G f hG P => ?_⟩
  let X := heavy G f (s + 1)
  have lower : ((s : ℝ) + 1) * X.card ≤ ((∑ x ∈ X, k G f x : ℕ) : ℝ) := by
    exact_mod_cast heavy_sum_le G f (s + 1)
  have upper := limit V C G f hG P X
  change (X.card : ℝ) ≤ _
  linarith

/-- Choose n > c(s + 2). The path and star partitions both contradict b). -/
theorem RealFew.without (h : RealFew F s) : WithoutBoth F s := by
  obtain ⟨c, limit⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c * (s + 2 : ℝ)))
  have pos : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have large : c * (s + 2 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have one : 1 ≤ n := (Nat.cast_pos (α := ℝ)).mp pos
  have no_path : ¬ F _ (fanGraph s n) := by
    intro hG
    have low := (Nat.cast_le (α := ℝ)).mpr (second_side (fan_exact s n))
    have high := limit _ _ _ _ hG (fanPart_parts s one)
    rw [Fintype.card_option, Fintype.card_fin] at high
    push_cast at high
    linarith
  have no_star : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)) := by
    intro hG
    have low := (Nat.cast_le (α := ℝ)).mpr (second_side (star_exact s n))
    have high := limit _ _ _ _ hG (starPart_parts s n)
    rw [Fintype.card_fin] at high
    push_cast at high
    linarith
  exact ⟨n, one, no_star, no_path⟩

/-- The constant 2d²(c′ + 1) obtained in c) → a) is an integer. -/
theorem real_of_outside (hF : MinorClosed F) (h : WithoutBoth F s) : RealLinear F s := by
  obtain ⟨c, bound⟩ := linear_of_outside hF h
  refine ⟨c, fun V C _ _ G f hG P X => ?_⟩
  exact_mod_cast bound V C G f hG P X

/-- Theorem 1.4 with arbitrary real constants, in the same order. -/
theorem real_closed_classes (hF : MinorClosed F) (s : ℕ) :
    [RealLinear F s, RealFew F s, WithoutBoth F s].TFAE := by
  tfae_have 1 → 2 := RealLinear.few
  tfae_have 2 → 3 := RealFew.without
  tfae_have 3 → 1 := real_of_outside hF
  tfae_finish

end SimpleGraph.Contacts
