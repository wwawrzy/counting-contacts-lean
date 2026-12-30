/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.ChosenArc

/-!
# Lemma 3.1. Groups of gaps and segments of the list

There are d marked neighbors including u. The other d − 1 marks
delimit g = d − 2 gaps, numbered 0, ..., g − 1. Starting on the left,
put s = r − 2 gaps in each group and the remainder in the last one.
The marked neighbors in group i have indices i*s + 1 through endGap i + 1.
The segments include all intervening vertices and both ends of the list.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {V C : Type} [Fintype V] {T : SimpleGraph V} {S : Sphere T}
  {f : V → C} {v : V} {p : ℕ → V} {pos : ℕ → ℕ} {s n g i a : ℕ}

/-- The number of groups is the integer quotient of the number of gaps
by the required number per group. -/
structure GapGroups (s n g : ℕ) : Prop where
  positive : 1 ≤ s
  many : 2 ≤ n
  count : n = g / s

namespace GapGroups

/-- Exclusive end of a group of gaps. -/
def stop (s n g i : ℕ) := if i + 1 = n then g else (i + 1) * s

def marks (s n g i : ℕ) := Icc (i * s + 1) (stop s n g i + 1)

/-- The indices in the link start after u. The first segment begins
at index 1. Only the last segment extends to the end of the list. -/
def segment (pos : ℕ → ℕ) (length s n i a : ℕ) : Prop :=
  0 < a ∧ a < length ∧ (i = 0 ∨ pos (i * s + 1) ≤ a) ∧
    (i + 1 = n ∨ a ≤ pos ((i + 1) * s + 1))

variable (D : GapGroups s n g)
include D

theorem room : n * s ≤ g := by
  rw [D.count]
  exact Nat.div_mul_le_self _ _

theorem last_group : stop s n g (n - 1) - (n - 1) * s = s + g % s := by
  have hn := D.many
  have eq : n - 1 + 1 = n := by omega
  have h := Nat.mod_add_div g s
  rw [← D.count, mul_comm s, ← eq, Nat.succ_mul] at h
  rw [stop, if_pos eq]
  omega

theorem bounds (hi : i < n) :
    (i + 1) * s ≤ stop s n g i ∧ stop s n g i ≤ g := by
  have le : (i + 1) * s ≤ g := (Nat.mul_le_mul_right s hi).trans D.room
  unfold stop
  split <;> omega

/-- Exactly s + 1 marked vertices, with all remaining gaps in the last group. -/
theorem exact_count (hi : i < n) :
    (marks s n g i).card = s + 1 + if i + 1 = n then g % s else 0 := by
  have h := (D.bounds hi).1
  rw [Nat.succ_mul] at h
  rw [marks, Nat.card_Icc]
  by_cases e : i + 1 = n
  · rw [if_pos e]
    have last := D.last_group
    rw [show n - 1 = i by omega] at last
    omega
  rw [stop, if_neg e, if_neg e, Nat.succ_mul]
  omega

theorem mark_count (hi : i < n) : s + 1 ≤ (marks s n g i).card := by
  rw [D.exact_count hi]
  exact Nat.le_add_right _ _

theorem indices (hi : i < n) {j : ℕ} (hj : j ∈ marks s n g i) :
    0 < j ∧ j ≤ g + 1 := by
  have h := (D.bounds hi).2
  obtain ⟨hl, hr⟩ := mem_Icc.mp hj
  omega

/-- Every gap belongs to a unique group. -/
theorem partition {k : ℕ} (hk : k < g) :
    ∃! i, i < n ∧ i * s ≤ k ∧ k < stop s n g i := by
  have hn := D.many
  have hs := D.positive
  let i := min (k / s) (n - 1)
  have hi : i < n := by unfold i; omega
  have lo : i * s ≤ k := (Nat.mul_le_mul_right s (min_le_left _ _)).trans
    (Nat.div_mul_le_self k s)
  have up : k < stop s n g i := by
    rw [stop]
    split
    · exact hk
    next h =>
      rw [← Nat.div_lt_iff_lt_mul hs]
      unfold i at *
      omega
  refine ⟨i, ⟨hi, lo, up⟩, ?_⟩
  rintro j ⟨hj, lo', up'⟩
  rcases lt_trichotomy j i with lt | eq | gt
  · rw [stop, if_neg (by omega)] at up'
    exact (up'.not_ge ((Nat.mul_le_mul_right s lt).trans lo)).elim
  · exact eq
  rw [stop, if_neg (by omega)] at up
  exact (up.not_ge ((Nat.mul_le_mul_right s gt).trans lo')).elim

/-- Each marked neighbor of a group lies on its segment. -/
theorem on_segment (M : MarkedLink S f v p pos g) (hi : i < n)
    {j : ℕ} (hj : j ∈ marks s n g i) :
    segment pos (nbr T v).card s n i (pos j) := by
  obtain ⟨positive, limit⟩ := D.indices hi hj
  have key := M.arc.mono positive limit
  rw [M.arc.zero] at key
  obtain ⟨lo, up⟩ := mem_Icc.mp hj
  refine ⟨key, (M.arc.le limit le_rfl).trans_lt M.last, .inr (M.arc.le lo limit), ?_⟩
  by_cases h : i + 1 = n
  · exact .inl h
  rw [stop, if_neg h] at up
  exact .inr (M.arc.le up (Nat.add_le_add_right ((Nat.mul_le_mul_right s hi).trans D.room) _))

/-- A segment contains no further marked neighbor on the list. -/
theorem mark_iff (M : MarkedLink S f v p pos g) (hi : i < n) {j : ℕ}
    (hj : 0 < j) (hlt : j ≤ g + 1) :
    segment pos (nbr T v).card s n i (pos j) ↔ j ∈ marks s n g i := by
  refine ⟨?_, fun h => D.on_segment M hi h⟩
  rintro ⟨_, _, lower, upper⟩
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · rcases lower with eq | le
    · simpa [eq] using hj
    have cap : i * s + 1 ≤ g + 1 :=
      Nat.add_le_add_right ((Nat.mul_le_mul_right s hi.le).trans D.room) 1
    exact le_of_not_gt fun h => le.not_gt (M.arc.mono h cap)
  rw [stop]
  split
  · exact hlt
  next h =>
    exact le_of_not_gt fun lt => (upper.resolve_left h).not_gt (M.arc.mono lt hlt)

/-- Consecutive segments intersect in their common marked endpoint only. -/
theorem shared (M : MarkedLink S f v p pos g) (hi : i + 1 < n) :
    segment pos (nbr T v).card s n i a ∧
      segment pos (nbr T v).card s n (i + 1) a ↔ a = pos ((i + 1) * s + 1) := by
  constructor
  · rintro ⟨⟨_, _, _, h⟩, _, _, h', _⟩
    exact le_antisymm (h.resolve_left hi.ne) (h'.resolve_left (Nat.succ_ne_zero _))
  rintro rfl
  have h := Nat.mul_le_mul_right s (Nat.le_succ i)
  have h' := (D.bounds hi).1
  rw [Nat.succ_mul (i + 1)] at h'
  exact ⟨D.on_segment M (by omega) (mem_Icc.mpr
    ⟨Nat.add_le_add_right h _, Nat.add_le_add_right (D.bounds (show i < n by omega)).1 _⟩),
    D.on_segment M hi (mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩

end GapGroups

end SimpleGraph.Contacts
