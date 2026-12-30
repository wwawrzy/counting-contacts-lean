/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Twelve

/-!
# West–Will lower bounds for every threshold at least twelve

Use consecutive pairs, with a triangle on three vertices in the odd
case. The triangle distributes the extra insertions with the required
rounding. The resulting order suffices throughout the range of the
contact upper bound.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace West

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : cube n ≤ G)
include h

theorem triple (hn : 3 ≤ n) (k : ℕ) :
    Boost G ((k * 3 + 1) / 2) (fun i => if i.val < 3 then k else 0) := by
  have ha := along h (show 0 < 1 by decide) (by omega) (by omega) ((k + 1) / 2)
  have hb := along h (show 1 < 2 by decide) (by omega) (by omega) ((k + 1) / 2)
  have hc := along h (show 0 < 2 by decide) (by omega) (by omega) (k / 2)
  rw [show (k * 3 + 1) / 2 = (k + 1) / 2 + (k + 1) / 2 + k / 2 by
    have : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
    rcases this with e|e <;> omega]
  exact ((ha.add hb).add hc).lower fun i => by split_ifs <;> omega

/-- Cover a prefix with an extra k incidences per old vertex. -/
theorem pairs (k : ℕ) {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ n) :
    Boost G ((k * m + 1) / 2) (fun i => if i.val < m then k else 0) := by
  by_cases h₀ : m = 2
  · subst m
    rw [show (k * 2 + 1) / 2 = k by omega]
    exact (along h (show 0 < 1 by decide) (by omega) (by omega) k).lower
      fun i => by split_ifs <;> omega
  by_cases h₁ : m = 3
  · subst m
    exact triple h hm' k
  have ha := pairs k (m := m - 2) (by omega) (by omega)
  have hb := along h (show m - 2 < m - 1 by omega) (by omega) (by omega) k
  have hh : k * m = k * (m - 2) + k * 2 := by rw [← Nat.mul_add, Nat.sub_add_cancel hm]
  rw [show (k * m + 1) / 2 = (k * (m - 2) + 1) / 2 + k by omega]
  exact (ha.add hb).lower fun i => by split_ifs <;> omega
termination_by m

theorem uniform (S : Sphere G) (hn : 3 ≤ n) (k : ℕ) :
    SingleHigh (12+k) (3 * n + 8 + (k * n + 1) / 2) n := by
  have ha := pairs h k (m := n) (by omega) le_rfl _ _ (twelve h S hn)
  have hb := ha.single (r := 12+k) (fun i => by simp [i.isLt])
  rwa [Fintype.card_fin] at hb

end West

theorem west_will {r q : ℕ} (hr : 12 ≤ r) (hq : 2 * r + 8 ≤ q) :
    SingleHigh r q ((2 * q - 16) / (r - 6)) := by
  let n := (2 * q - 16) / (r - 6)
  have hp : 0 < r - 6 := by omega
  have hn : 3 ≤ n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have h1 : n * (r - 6) ≤ 2 * q - 16 := Nat.div_mul_le_self _ _
  have h2 : n * (r - 6) = (r - 12) * n + 6 * n := by
    rw [mul_comm n,← Nat.add_mul,show r - 12 + 6 = r - 6 by omega]
  obtain ⟨G,hg,⟨S⟩⟩ := West.base hn
  have hh := West.uniform hg S hn (r - 12)
  rw [show 12 + (r - 12) = r by omega] at hh
  exact hh.pad (by omega) (by omega)

end SimpleGraph.Contacts
