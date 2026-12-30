/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts

/-!
# The common inequality for Theorem 1.3

For the m vertices having at least r contacts, the sum is at least rm.
The three bounds in Theorem 1.2 apply once m is at least four.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}
  {m q r : ℕ}

/-- The displayed inequality at the beginning of the proof of Theorem 1.3. -/
theorem allowed (hG : G.IsPlanar) (P : Parts G f) (order : Fintype.card C = q)
    (size : (heavy G f r).card = m) (hq : 3 ≤ q) (hm : 4 ≤ m) :
    r * m ≤ min (2 * m + 4 * q - 12) (min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16)) := by
  have bound := (heavy_sum_le G f r).trans
    (sums_upper hG P (heavy G f r) (by omega) (by omega))
  rwa [size, order] at bound

/-- The same inequality for every attainable m, before any split on r. -/
def AllAllowed (r q : ℕ) : Prop :=
  ∀ m ∈ contactCounts r q, 4 ≤ m →
    r * m ≤ min (2 * m + 4 * q - 12) (min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16))

theorem all_allowed (hq : 3 ≤ q) : AllAllowed r q := by
  rintro m ⟨V, C, _, _, G, f, hG, P, order, size⟩ hm
  exact allowed hG P order size hq hm

theorem four_le_first (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 72 ≤ q) :
    4 ≤ (4 * q - 12) / (r - 2) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- An upper bound for m ≥ 4 suffices for all attainable m. -/
def FromFour (counts : Set ℕ) (u : ℕ) : Prop :=
  (∀ m ∈ counts, 4 ≤ m → m ≤ u) → ∀ m ∈ counts, m ≤ u

/-- Lemma 2.4 in the case r = 11 requires at least four vertices.
Before splitting on r, dispose of m ≤ 3 by strict comparison with
the proposed maximum. -/
theorem enough_from_four (counts : Set ℕ) {u : ℕ} (large : 4 ≤ u) :
    FromFour counts u := by
  intro bound m feasible
  by_cases small : m ≤ 3
  · have below : m < u := by omega
    exact below.le
  exact bound m feasible (by omega)

/-- For r ≤ 5 use the first expression. -/
theorem first_expression (hr : 3 ≤ r)
    (reduce : FromFour (contactCounts r q) ((4 * q - 12) / (r - 2)))
    (inequality : AllAllowed r q) :
    ∀ m ∈ contactCounts r q, m ≤ (4 * q - 12) / (r - 2) := by
  apply reduce
  intro m feasible hm
  have bound := (inequality m feasible hm).trans (min_le_left _ _)
  -- Subtract 2m. Division by r − 2 is legitimate since r ≥ 3.
  have subtracted : (r - 2) * m ≤ 4 * q - 12 := by
    rw [Nat.sub_mul]
    omega
  have positive : 0 < r - 2 := by omega
  rw [Nat.le_div_iff_mul_le positive, mul_comm m]
  exact subtracted

end SimpleGraph.Contacts
