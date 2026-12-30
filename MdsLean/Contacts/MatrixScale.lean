/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size of the counting example

Choose m so that 32m² ≤ log₂ t < 32(m+1)². For tm vertices the
number of tests is twice t to the power tm. There are enough pairs
of small fibers to save more than that factor in the matrix count.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace MatrixCount

variable {m t : ℕ}

def testsExponent (t m : ℕ) := 2 + t * m * (32 * (m + 1) ^ 2)

/-- There are t^(tm) choices of the labels and two colors. -/
theorem tests_lt (hi : t < 2 ^ (32 * (m + 1) ^ 2)) :
    t ^ (t * m) * 2 < 2 ^ testsExponent t m := by
  let k := 32 * (m + 1) ^ 2
  have cmp := Nat.pow_le_pow_left hi.le (t * m)
  rw [← pow_mul, Nat.mul_comm (32 * (m + 1) ^ 2)] at cmp
  rw [testsExponent, Nat.add_comm, pow_add]
  have pos : 0 < 2 ^ (t * m * k) := Nat.pow_pos (by decide)
  change t ^ (t * m) * 2 < 2 ^ (t * m * k) * 2 ^ 2
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ cmp)
    (Nat.mul_lt_mul_of_pos_left (by decide) pos)

/-- The factor 128 allows for rounding t/4 down and for the two
additional bits in the test count. -/
theorem budget (hm : 1 ≤ m) (lo : 2 ^ (32 * m ^ 2) ≤ t) :
    128 * 2 ^ (8 * m ^ 2) * m * (32 * (m + 1) ^ 2) ≤ t := by
  have m1 : m + 1 ≤ 2 ^ m := m.lt_two_pow_self
  have m2 := Nat.pow_le_pow_left m1 2
  calc
    _ ≤ 128 * 2 ^ (8 * m ^ 2) * 2 ^ m * (32 * (2 ^ m) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ((show m ≤ 2 ^ m by omega))) (Nat.mul_le_mul_left _ m2)
    _ = 2 ^ (7 + 8 * m ^ 2 + m + (5 + m * 2)) := by
      rw [pow_add, pow_add, pow_add, pow_add _ 5, pow_mul _ m]
      rfl
    _ ≤ 2 ^ (32 * m ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ t := lo

theorem enough_pairs (hm : 1 ≤ m) (lo : 2 ^ (32 * m ^ 2) ≤ t) :
    2 ^ (8 * m ^ 2) * testsExponent t m ≤ t / 4 * (t / 4) := by
  have lower : 8 ≤ t := le_trans (show 8 = 2 ^ 3 from rfl).le
    ((Nat.pow_le_pow_right (by decide) (show 3 ≤ 32 * m ^ 2 by nlinarith)).trans lo)
  have short : t ≤ 8 * (t / 4) := by omega
  have big : 2 ≤ t * m * (32 * (m + 1) ^ 2) := by
    have := Nat.mul_le_mul (show 1 ≤ t * m from Nat.mul_pos (by omega) hm)
      (show 2 ≤ 32 * (m + 1) ^ 2 by nlinarith)
    simpa using this
  have bound : 64 * (2 ^ (8 * m ^ 2) * testsExponent t m) ≤ t * t := by
    calc
      _ ≤ 64 * (2 ^ (8 * m ^ 2) * (2 * (t * m * (32 * (m + 1) ^ 2)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold testsExponent; omega))
      _ = (128 * 2 ^ (8 * m ^ 2) * m * (32 * (m + 1) ^ 2)) * t := by ring
      _ ≤ t * t := Nat.mul_le_mul_right _ (budget hm lo)
  have square := Nat.mul_le_mul short short
  rw [show 8 * (t / 4) * (8 * (t / 4)) = 64 * (t / 4 * (t / 4)) by ring] at square
  exact Nat.le_of_mul_le_mul_left (bound.trans square) (by decide)

/-- For sufficiently large t, the largest m satisfying the lower
inequality is at least four. -/
theorem scale (ht : 2 ^ (32 * 4 ^ 2) ≤ t) :
    ∃ m : ℕ, 4 ≤ m ∧ 2 ^ (32 * m ^ 2) ≤ t ∧ t < 2 ^ (32 * (m + 1) ^ 2) := by
  let S := (range (t + 1)).filter fun m => 2 ^ (32 * m ^ 2) ≤ t
  have large : 4 ≤ t := (show 4 ≤ 2 ^ (32 * 4 ^ 2) from Nat.pow_le_pow_right (n := 2)
    (by decide) (by decide : 2 ≤ 32 * 4 ^ 2)).trans ht
  have four : 4 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), ht⟩
  let m := S.max' ⟨4, four⟩
  have hm : 4 ≤ m := le_max' S 4 four
  refine ⟨m, hm, (mem_filter.mp (max'_mem S ⟨4, four⟩)).2, ?_⟩
  by_contra! h
  have le : m + 1 ≤ t := by
    refine le_trans (m + 1).lt_two_pow_self.le ?_
    exact (Nat.pow_le_pow_right (by decide)
      (show m + 1 ≤ 32 * (m + 1) ^ 2 by nlinarith)).trans h
  have more : m + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  have : m + 1 ≤ m := le_max' S _ more
  omega

end MatrixCount

end SimpleGraph.Contacts
