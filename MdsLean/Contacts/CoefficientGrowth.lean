/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import MdsLean.Contacts.MatrixGraph
import MdsLean.Contacts.MatrixScale

/-!
# The lower bound on c in the discussion of the open problem

For large t a graph excluding K_t can have average degree at least
a constant times t√(log t). Apply the contact bound to all vertices
with singleton parts, as in the manuscript. This gives a lower
bound on c for the coefficient t − 3, also for real constants.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace MatrixCount

/-- Convert the scale used to count matrices to the natural logarithm. -/
theorem log_scale {t m : ℕ} (ht : 0 < t) (hm : 1 ≤ m)
    (hi : t < 2 ^ (32 * (m + 1) ^ 2)) :
    Real.sqrt (Real.log (t : ℝ)) ≤ 12 * m := by
  have pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have one : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have bound : (t : ℝ) ≤ (2 : ℝ) ^ (32 * (m + 1) ^ 2) := by exact_mod_cast hi.le
  have logtwo : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (Real.log_le_log pos bound).trans ?_⟩
  rw [Real.log_pow]
  push_cast
  have sq : ((m : ℝ) + 1) ^ 2 ≤ (2 * m : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [one]) 2
  calc
    _ ≤ 32 * ((m : ℝ) + 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left logtwo (by positivity)
    _ ≤ (12 * (m : ℝ)) ^ 2 := by linarith only [sq, sq_nonneg (m : ℝ)]

/-- A dense graph with no complete minor of order t. The lower bound
is on its degree sum, so there is no rounding in the average. -/
theorem example_graph (t : ℕ) (ht : 2 ^ (32 * 4 ^ 2) ≤ t) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin (t * m))),
      4 ≤ m ∧ Real.sqrt (Real.log (t : ℝ)) ≤ 12 * m ∧ G.IsKMinorFree t ∧
      (t * m) * (t * m - 1) ≤ 2 * ∑ x, (nbr G x).card := by
  obtain ⟨m, hm, lo, hi⟩ := scale ht
  have pos : 0 < t := (Nat.pow_pos (by decide : 0 < 2)).trans_le lo
  obtain ⟨G, free, many⟩ := dense_graph (Fin (t * m)) pos (Fintype.card_fin _)
    (by omega) (enough_pairs (by omega) lo) (tests_lt hi)
  rw [Fintype.card_fin] at many
  exact ⟨m, G, hm, log_scale pos (by omega) hi, free, many⟩

end MatrixCount

/-- Singleton parts turn all contacts into degrees. Thus the
coefficient plus the constant bounds the average degree. -/
theorem singleton_degree_bound {t : ℕ} {c : ℝ} (h : ∀ (V C : Type) [Fintype V] [Fintype C]
    (G : SimpleGraph V) (f : V → C), G.IsKMinorFree t → Parts G f → ∀ X : Finset V,
      ((∑ x ∈ X, k G f x : ℕ) : ℝ) ≤ ((t : ℝ) - 3) * X.card + c * Fintype.card C)
    {V : Type} [Fintype V] {G : SimpleGraph V} (free : G.IsKMinorFree t) :
    ((∑ x, (nbr G x).card : ℕ) : ℝ) ≤ ((t : ℝ) - 3 + c) * Fintype.card V := by
  have bound := h V V G id free (singleton_parts G) univ
  simp_rw [k_id] at bound
  rwa [card_univ, ← add_mul] at bound

/-- For all sufficiently large t the constant c for the class of
graphs without a K_t minor is at least t√(log t)/48. -/
theorem constant_growth {t : ℕ} (ht : 2 ^ (32 * 4 ^ 2) ≤ t) (c : ℝ)
    (h : ∀ (V C : Type) [Fintype V] [Fintype C]
      (G : SimpleGraph V) (f : V → C), G.IsKMinorFree t → Parts G f → ∀ X : Finset V,
        ((∑ x ∈ X, k G f x : ℕ) : ℝ) ≤ ((t : ℝ) - 3) * X.card + c * Fintype.card C) :
    (t : ℝ) * Real.sqrt (Real.log t) ≤ 48 * c := by
  have upper := @singleton_degree_bound t c h
  obtain ⟨m, G, hm, scale, free, many⟩ := MatrixCount.example_graph t ht
  have bound := @upper _ _ _ free
  rw [Fintype.card_fin, Nat.cast_mul] at bound
  have pos : 0 < t := (Nat.pow_pos (by decide : 0 < 2)).trans_le ht
  have order : 1 ≤ t * m := Nat.mul_pos pos (by omega)
  have lower : (t : ℝ) * m * ((t : ℝ) * m - 1) ≤
      2 * ((∑ x, (nbr G x).card : ℕ) : ℝ) := by
    have le := (Nat.cast_le (α := ℝ)).mpr many
    rwa [Nat.cast_mul, Nat.cast_sub order, Nat.cast_mul, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at le
  have avg : (t : ℝ) * m - 1 ≤ 2 * ((t : ℝ) - 3 + c) := by
    have posM : 0 < m := by omega
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (t : ℝ) * m)
    linarith
  have four : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have four_t := mul_le_mul_of_nonneg_left four (Nat.cast_nonneg (α := ℝ) t)
  have log_t := mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℝ) t)
  linarith

end SimpleGraph.Contacts
