/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.GridSphere
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A family of triangular tori

Use Z/(2m) × Z/2. The two generating translations are (1,0) and (2,1),
so the third positive direction is (1,1). Reduction modulo two gives
three different nonzero classes. The condition m ≥ 3 prevents any
direction from coinciding with its own negative.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Torus

abbrev Group (m : ℕ) := ZMod (2 * m) × ZMod 2

def d (m : ℕ) : Fin 6 → Group m
  | 0 => (1,0)
  | 1 => (2,1)
  | 2 => (1,1)
  | 3 => -(1,0)
  | 4 => -(2,1)
  | 5 => -(1,1)

def color : Fin 6 → ZMod 2 × ZMod 2
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (1,1)
  | 3 => (1,0)
  | 4 => (0,1)
  | 5 => (1,1)

variable {m : ℕ}

theorem opposite (m : ℕ) (i : Fin 6) : d m (i + 3) = -d m i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact (neg_neg _).symm
  · exact (neg_neg _).symm
  · exact (neg_neg _).symm

theorem triangle (m : ℕ) (i : Fin 6) : d m i + d m (i + 2) = d m (i + 1) := by
  fin_cases i
  · change ((1,0) : Group m) + (1,1) = (2,1)
    exact Prod.ext (one_add_one_eq_two) (zero_add _)
  · change ((2,1) : Group m) + -(1,0) = (1,1)
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_neg]; ring
    · simp only [Prod.snd_add, Prod.snd_neg]; decide
  · change ((1,1) : Group m) + -(2,1) = -(1,0)
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_neg]; ring
    · simp only [Prod.snd_add, Prod.snd_neg]; decide
  · change -((1,0) : Group m) + -(1,1) = -(2,1)
    rw [← neg_add]; congr 1
    exact Prod.ext (one_add_one_eq_two) (zero_add _)
  · change -((2,1) : Group m) + (1,0) = -(1,1)
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_neg]; ring
    · simp only [Prod.snd_add, Prod.snd_neg]; decide
  · change -((1,1) : Group m) + (2,1) = (1,0)
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_neg]; ring
    · simp only [Prod.snd_add, Prod.snd_neg]; decide

def modTwo (v : Group m) : ZMod 2 × ZMod 2 :=
  (ZMod.castHom (Nat.dvd_mul_right 2 m) (ZMod 2) v.1, v.2)

theorem mod_add (v w : Group m) : modTwo (v + w) = modTwo v + modTwo w := by
  simp [modTwo]

theorem mod_double (v : Group m) : modTwo (v + v) = 0 := by
  rw [mod_add]
  exact (by decide : ∀ a : ZMod 2 × ZMod 2, a + a = 0) _

theorem mod_d (m : ℕ) (i : Fin 6) : modTwo (d m i) = color i := by
  fin_cases i <;> simp [modTwo, d, color, -ZMod.castHom_apply, map_ofNat] <;> decide

theorem odd (m : ℕ) (i : Fin 6) (v : Group m) : d m i ≠ v + v := by
  intro e
  have hh := congrArg modTwo e
  rw [mod_d, mod_double] at hh
  exact (by decide : ∀ i, color i ≠ 0) _ hh

theorem parity (m : ℕ) (i j : Fin 6) (v : Group m) (e : d m i + d m j = v + v) :
    i = j ∨ i = j + 3 := by
  have hh := congrArg modTwo e
  rw [mod_add, mod_d, mod_d, mod_double] at hh
  exact (by decide : ∀ i j, color i + color j = 0 → i = j ∨ i = j + 3) _ _ hh

end Torus

end SimpleGraph.Contacts
