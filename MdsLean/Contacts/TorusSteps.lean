/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Torus

/-!
# Distinct directions, generation, and fixed points

The only coordinates equal to their negatives modulo 2m are 0 and m.
The second coordinate is always fixed. Each first coordinate is reachable
by unit steps, followed if needed by a step (1,1).
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Torus

variable {m : ℕ}

theorem short_not_fixed (h : 3 ≤ m) :
    (1 : ZMod (2 * m)) ≠ -1 ∧ (2 : ZMod (2 * m)) ≠ -2 := by
  have aux (n : ℕ) (hn : 0 < n) (hl : n < 2 * m) : (n : ZMod (2 * m)) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff n _).mp (Nat.not_dvd_of_pos_of_lt hn hl)
  have ht := aux 2 (by decide) (by omega)
  have hf := aux 4 (by decide) (by omega)
  norm_num at ht hf
  constructor
  · intro e
    apply ht
    simpa only [one_add_one_eq_two] using (eq_neg_iff_add_eq_zero.mp e)
  · intro e
    apply hf
    have hh := eq_neg_iff_add_eq_zero.mp e
    norm_num at hh
    exact hh

theorem not_fixed (h : 3 ≤ m) (i : Fin 6) : d m i ≠ -d m i := by
  obtain ⟨h1,h2⟩ := short_not_fixed h
  intro he
  have hx := congrArg Prod.fst he
  fin_cases i <;> simp only [d, Prod.fst_neg, neg_neg] at hx <;>
    first | exact h1 hx | exact h2 hx | exact h1 hx.symm | exact h2 hx.symm

theorem distinct (h : 3 ≤ m) : Function.Injective (d m) := by
  intro i j e
  rcases parity m i j (d m j) (congrArg (· + d m j) e) with hh | hh
  · exact hh
  rw [hh, opposite] at e
  exact (not_fixed h j e.symm).elim

variable [NeZero (2 * m)]

theorem generate (P : Group m → Prop) (h0 : P 0)
    (hs : ∀ v i, P v → P (v + d m i)) : ∀ v, P v := by
  have row (x : ZMod (2 * m)) : P (x, 0) := by
    have grow (n : ℕ) : P (n, 0) := by
      induction n with
      | zero => rw [Nat.cast_zero]; exact h0
      | succ n ih =>
        rw [Nat.cast_succ]
        have hh := hs _ 0 ih
        change P (((n : ZMod (2 * m)), (0 : ZMod 2)) + ((1, 0) : Group m)) at hh
        simpa using hh
    simpa only [ZMod.natCast_zmod_val] using grow x.val
  rintro ⟨x, y⟩
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) y with rfl | rfl
  · exact row _
  · have hh := hs _ 2 (row (x-1))
    change P ((x-1, 0) + ((1, 1) : Group m)) at hh
    simpa using hh

def directions (h : 3 ≤ m) : Directions (Group m) where
  d := d m
  opposite := opposite m
  triangle := triangle m
  distinct := distinct h
  odd := odd m
  parity := parity m
  generate := generate

theorem fixed_iff (x : ZMod (2 * m)) : x = -x ↔ x = 0 ∨ x = (m : ZMod (2 * m)) := by
  constructor
  · intro e
    by_cases hz : x = 0
    · exact .inl hz
    haveI : NeZero x := ⟨hz⟩
    have hh := congrArg ZMod.val e
    rw [ZMod.val_neg_of_ne_zero] at hh
    have := ZMod.val_lt x
    have he : x.val = m := by omega
    exact .inr ((ZMod.natCast_zmod_val x).symm.trans (congrArg Nat.cast he))
  · rintro (rfl | rfl)
    · rw [neg_zero]
    · rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul]

theorem fixed_count (h : 3 ≤ m) : (Fold.fixed (Group m)).card = 4 := by
  have hs : Fold.fixed (Group m) =
      ({0, (m : ZMod (2 * m))} : Finset (ZMod (2 * m))) ×ˢ (univ : Finset (ZMod 2)) := by
    ext ⟨x,y⟩
    have hy : y = -y := (by decide : ∀ v : ZMod 2, v = -v) y
    simp only [Fold.mem_fixed, Prod.neg_mk, Prod.mk.injEq, fixed_iff, ← hy, and_true,
      mem_product, mem_univ, mem_insert, mem_singleton]
  have hn : (0 : ZMod (2 * m)) ≠ m := Ne.symm
    (mt (ZMod.natCast_eq_zero_iff m _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  rw [hs, card_product, card_pair hn, card_univ, ZMod.card]

end Torus

end SimpleGraph.Contacts
