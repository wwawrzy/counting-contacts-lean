/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Parity

/-!
# The value at six contacts for even and odd orders
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- The exact target at six contacts, including q ≤ 6. -/
def six (q : ℕ) : ℕ := if q ≤ 6 then 0 else 2 * (q / 2) - 4

theorem six_even {q : ℕ} (h : 7 ≤ q) (e : Even q) : six q + 4 = q := by
  obtain ⟨m, hm⟩ := e
  unfold six
  split <;> omega

theorem six_odd {q : ℕ} (h : 7 ≤ q) (e : ¬ Even q) : six q + 5 = q := by
  have hn : q ≠ q / 2 + q / 2 := fun hh => e ⟨_, hh⟩
  unfold six
  split <;> omega

end SimpleGraph.Contacts
