/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elementary counting bound for independent sets of entries

For the order of the constant in the discussion of the open problem we need dense
graphs with no complete minor of order t. We supply the lower-bound
example by counting Boolean matrices. This file handles the counting
step on arbitrary disjoint sets of entries. No probability measure is
needed.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace MatrixCount

variable {α ι : Type} [Fintype α] [DecidableEq α]

/-- Matrices with an entry of the specified color in each selected block. -/
def hits (blocks : ι → Finset α) (c : Bool) (J : Finset ι) : Finset (α → Bool) :=
  univ.filter fun f => ∀ j ∈ J, ∃ x ∈ blocks j, f x = c

theorem mem_hits {blocks : ι → Finset α} {c : Bool} {J : Finset ι} {f : α → Bool} :
    f ∈ hits blocks c J ↔ ∀ j ∈ J, ∃ x ∈ blocks j, f x = c := by
  simp [hits]

/-- Forget the entries in one new block. Of its 2^k fillings, the
constant filling with the other color is forbidden. -/
theorem one_block (blocks : ι → Finset α)
    (disj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) (c : Bool)
    (i : ι) (J : Finset ι) (hi : i ∉ J) :
    (hits blocks c (insert i J)).card * 2 ^ (blocks i).card ≤
      (hits blocks c J).card * (2 ^ (blocks i).card - 1) := by
  let R := blocks i
  let read (f : α → Bool) : R → Bool := fun x => f x.val
  let write (f : α → Bool) (a : R → Bool) : α → Bool :=
    fun x => if h : x ∈ R then a ⟨x, h⟩ else f x
  let swap : (α → Bool) × (R → Bool) → (α → Bool) × (R → Bool) :=
    fun p => (write p.1 p.2, read p.1)
  have inv : Function.Involutive swap := by
    rintro ⟨f, a⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases hx : x ∈ R <;> simp [swap, write, read, hx]
    · simp [swap, write, read, x.property]
  let all : Finset (R → Bool) := univ
  let valid := all.erase (fun _ => !c)
  have into : Set.MapsTo swap
      (↑(hits blocks c (insert i J) ×ˢ all)) (↑(hits blocks c J ×ˢ valid)) := by
    rintro ⟨f, a⟩ h
    have old := mem_hits.mp (mem_product.mp h).1
    refine mem_product.mpr ⟨mem_hits.mpr ?_, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
    · intro j hj
      obtain ⟨x, hx, eq⟩ := old j (mem_insert_of_mem hj)
      have hR : x ∉ R :=
        fun hx' => disjoint_left.mp (disj i j fun e => hi (e ▸ hj)) hx' hx
      exact ⟨x, hx, (dif_neg hR).trans eq⟩
    · obtain ⟨x, hx, eq⟩ := old i (mem_insert_self _ _)
      intro bad
      have ne : f x = !c := congrFun bad ⟨x, hx⟩
      change f x = c at eq
      rw [eq] at ne
      cases c <;> contradiction
  have cmp := card_le_card_of_injOn swap into inv.injective.injOn
  have count : all.card = 2 ^ (blocks i).card := by
    rw [show all = univ from rfl, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  have count' : valid.card = all.card - 1 := card_erase_of_mem (mem_univ _)
  rwa [card_product, card_product, count', count] at cmp

/-- Replacing the number of fillings of a block by a larger number
gives a weaker bound. -/
theorem enlarge {a b k B : ℕ} (hk : 0 < k) (le : k ≤ B)
    (h : a * k ≤ b * (k - 1)) : a * B ≤ b * (B - 1) := by
  have small : a ≤ b := Nat.le_of_mul_le_mul_right
    (h.trans (Nat.mul_le_mul_left b (Nat.sub_le _ _))) hk
  have rest := Nat.mul_le_mul_right (B - k) small
  have eq : k + (B - k) = B := by omega
  have eq' : k - 1 + (B - k) = B - 1 := by omega
  simpa only [← Nat.mul_add, eq, eq'] using Nat.add_le_add h rest

/-- After imposing p disjoint conditions, at most the fraction
((B−1)/B)^p of all matrices remain. -/
theorem many_blocks (blocks : ι → Finset α)
    (disj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) (c : Bool)
    (J : Finset ι) (B : ℕ) (size : ∀ i ∈ J, 2 ^ (blocks i).card ≤ B) :
    (hits blocks c J).card * B ^ J.card ≤
      Fintype.card (α → Bool) * (B - 1) ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simp [hits]
  | @insert i J hi ih =>
    have step := enlarge (Nat.pow_pos (by decide : 0 < 2)) (size i (mem_insert_self _ _))
      (one_block blocks disj c i J hi)
    have prev := ih fun j hj => size j (mem_insert_of_mem hj)
    rw [card_insert_of_notMem hi, pow_succ, pow_succ]
    calc
      _ = ((hits blocks c (insert i J)).card * B) * B ^ J.card := by ring
      _ ≤ ((hits blocks c J).card * (B - 1)) * B ^ J.card := Nat.mul_le_mul_right _ step
      _ = ((hits blocks c J).card * B ^ J.card) * (B - 1) := by ring
      _ ≤ (Fintype.card (α → Bool) * (B - 1) ^ J.card) * (B - 1) :=
        Nat.mul_le_mul_right _ prev
      _ = _ := by ring

/-- The first two terms of the binomial expansion, by induction. -/
theorem binomial (a k : ℕ) :
    (a + k + 1) * a ^ k ≤ (a + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((a + (k + 1) + 1) * a) * a ^ k := by rw [pow_succ]; ring
      _ ≤ ((a + k + 1) * (a + 1)) * a ^ k :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((a + k + 1) * a ^ k) * (a + 1) := by ring
      _ ≤ (a + 1) ^ (k + 1) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem half (B : ℕ) (pos : 0 < B) :
    2 * (B - 1) ^ B ≤ B ^ B := by
  cases B with
  | zero => omega
  | succ a =>
    rw [Nat.add_sub_cancel]
    calc
      _ = (2 * a) * a ^ a := by rw [pow_succ]; ring
      _ ≤ (a + a + 1) * a ^ a := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (a + 1) ^ (a + 1) := binomial a a

/-- Every B blocks therefore save a factor of two. -/
theorem saving {B p l : ℕ} (pos : 0 < B) (large : B * l ≤ p) :
    2 ^ l * (B - 1) ^ p ≤ B ^ p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le large
  rw [pow_add, pow_add, pow_mul, pow_mul, ← Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (half B pos) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem sparse (blocks : ι → Finset α)
    (disj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) (c : Bool)
    (J : Finset ι) {B l : ℕ} (pos : 0 < B)
    (size : ∀ i ∈ J, 2 ^ (blocks i).card ≤ B) (large : B * l ≤ J.card) :
    (hits blocks c J).card * 2 ^ l ≤ Fintype.card (α → Bool) := by
  have count := many_blocks blocks disj c J B size
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos : 0 < B ^ J.card)
  calc
    _ = ((hits blocks c J).card * B ^ J.card) * 2 ^ l := by ring
    _ ≤ (Fintype.card (α → Bool) * (B - 1) ^ J.card) * 2 ^ l :=
      Nat.mul_le_mul_right _ count
    _ = Fintype.card (α → Bool) * (2 ^ l * (B - 1) ^ J.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (saving pos large)

/-- If fewer than 2^l tests each accept at most a 2^(-l) fraction
of all matrices, some matrix passes none of them. -/
theorem avoid [Fintype ι] (tests : ι → Finset (α → Bool)) {l : ℕ}
    (few : Fintype.card ι < 2 ^ l)
    (small : ∀ i, (tests i).card * 2 ^ l ≤ Fintype.card (α → Bool)) :
    ∃ f : α → Bool, ∀ i, f ∉ tests i := by
  by_contra! h
  have covers : (univ : Finset (α → Bool)) ⊆ univ.biUnion tests := by
    intro f _
    obtain ⟨i, hi⟩ := h f
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  have bound := (card_le_card covers).trans (card_biUnion_le)
  rw [card_univ] at bound
  have cmp : Fintype.card (α → Bool) * 2 ^ l ≤
      Fintype.card ι * Fintype.card (α → Bool) := by
    refine (Nat.mul_le_mul_right _ bound).trans ?_
    rw [sum_mul]
    simpa only [sum_const, nsmul_eq_mul, card_univ] using
      sum_le_sum (s := univ) (fun i _ => small i)
  rw [Nat.mul_comm] at cmp
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right cmp Fintype.card_pos)) few

end MatrixCount

end SimpleGraph.Contacts
