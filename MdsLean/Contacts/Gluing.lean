/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import MdsLean.Contacts.Allowed
import MdsLean.Contacts.PathBlocks
import MdsLean.Contacts.EvenWheels
import MdsLean.Contacts.WheelChain

/-!
# Lemma 3.2 and Theorem 1.3 for r ≤ 5

The chosen triangulations have at most one nonzero remainder. Consequently
rounding each summand gives the same answer as rounding the total.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- In a triangulation, every vertex has at least two neighbors. -/
theorem Sphere.two_le {V : Type*} [Fintype V] {T : SimpleGraph V} (S : Sphere T) {x y : V}
    (h : T.Adj x y) : 2 ≤ (nbr T x).card :=
  one_lt_card.mpr ⟨y, mem_nbr.mpr h, S.next x y, mem_nbr.mpr (S.first h), (S.next_distinct h).2.symm⟩

/-- Each of the 3q − 6 edges contributes twice to the degree sum. -/
theorem Sphere.ordinary_degrees {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T) :
    (∑ v, (nbr T v).card) + 12 = 6 * Fintype.card V := by
  have edges := S.edge_total
  rw [degree_edge_count]
  omega

/-- The sum of the numbers deg(v) − 2 in any triangulation. -/
theorem Sphere.excess {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T)
    (hq : 3 ≤ Fintype.card V) :
    (∑ v, ((nbr T v).card - 2)) + 12 = 4 * Fintype.card V := by
  have size := S.ordinary_degrees
  have hd (v : V) : 2 ≤ (nbr T v).card := by
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := S.connected.exists_adj_of_nontrivial v
    exact S.two_le hw
  have total : (∑ v, ((nbr T v).card - 2)) + ∑ _v : V, 2 = ∑ v, (nbr T v).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hd v)
  rw [sum_const, card_univ, smul_eq_mul] at total
  omega

/-- The value of the sum before rounding. -/
theorem Sphere.unrounded {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T)
    (hq : 3 ≤ Fintype.card V) (r : ℕ) :
    (∑ v, (↑((nbr T v).card - 2) : ℚ) / ↑(r - 2)) =
      (↑(4 * Fintype.card V - 12) : ℚ) / ↑(r - 2) := by
  have total := S.excess hq
  have eq : ∑ v, ((nbr T v).card - 2) = 4 * Fintype.card V - 12 := by omega
  rw [← sum_div, ← Nat.cast_sum, eq]

/-- Every fraction other than the one at z is integral. Hence the sum
of the individual floors equals the floor of the unrounded sum. -/
theorem round_except_one {V : Type} [Fintype V] (f : V → ℕ) {d : ℕ} (hd : 0 < d) (z : V)
    (divides : ∀ v ≠ z, d ∣ f v) :
    (∑ v, f v / d) = ⌊∑ v, (f v : ℚ) / d⌋₊ := by
  rw [← sum_div, ← Nat.cast_sum, Nat.floor_div_eq_div]
  have small : ∑ v, f v % d < d := by
    rw [sum_eq_single_of_mem z (mem_univ _) ?_]
    · exact Nat.mod_lt _ hd
    exact fun v _ ne => Nat.mod_eq_zero_of_dvd (divides v ne)
  have total : d * (∑ v, f v / d) + ∑ v, f v % d = ∑ v, f v := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.div_add_mod _ _
  set s := ∑ v, f v / d
  have next : (s + 1) * d = d * s + d := by ring
  have prod : s * d = d * s := Nat.mul_comm _ _
  exact le_antisymm ((Nat.le_div_iff_mul_le hd).mpr (by omega))
    (Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (by omega)))

/-- All the numbers deg(v) − 2 except possibly one are divisible by r − 2. -/
def Rests (r n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : Tile G),
    Fintype.card W = n ∧ ∃ z, ∀ v ≠ z, (r - 2) ∣ ((nbr G v).card - 2)

/-- With at most one exception, rounding before and after the sum gives
the same number. Only the remainder at z can occur. -/
theorem Rests.sum_eq {r q : ℕ} (hr : 3 ≤ r) (hq : 3 ≤ q) (h : Rests r q) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), Nonempty (Sphere T) ∧ Fintype.card V = q ∧
      ∑ v, ((nbr T v).card - 2) / (r - 2) = (4 * q - 12) / (r - 2) := by
  obtain ⟨V, _, T, L, hn, z, divides⟩ := h
  refine ⟨V, inferInstance, T, ⟨L.S⟩, hn, ?_⟩
  have fractions := L.S.unrounded (by omega) r
  have rounded := round_except_one (fun v => (nbr T v).card - 2) (d := r - 2)
    (by omega) z divides
  rw [fractions, Nat.floor_div_eq_div, hn] at rounded
  exact rounded

/-- For r = 3 every triangulation works. -/
theorem rests_three {q : ℕ} (hq : 3 ≤ q) : Rests 3 q := by
  obtain ⟨V, _, T, L, hn, _⟩ := stacked hq
  exact ⟨V, inferInstance, T, L, hn, L.x, fun _ _ => one_dvd _⟩

/-- For r = 4, divisibility of d − 2 is equivalent to even degree. -/
theorem even_for_four {d : ℕ} (hd : 2 ≤ d) : (4 - 2) ∣ d - 2 ↔ d % 2 = 0 := by
  omega

/-- For r = 5, the corresponding residue is two modulo three. -/
theorem two_for_five {d : ℕ} (hd : 2 ≤ d) : (5 - 2) ∣ d - 2 ↔ d % 3 = 2 := by
  omega

/-- For r = 4 both wheel constructions give even degrees everywhere. -/
theorem rests_four {q : ℕ} (hq : 8 ≤ q) : Rests 4 q := by
  have enough (d : ℕ) (hd : 2 ≤ d) := (even_for_four hd).mpr
  obtain ⟨V, _, T, L, hn, degrees⟩ := even_wheels (q := q) (by omega) (fun _ => by omega)
  have every (i : V) : (4 - 2) ∣ (nbr T i).card - 2 := by
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, edge⟩ := L.S.connected.exists_adj_of_nontrivial i
    exact enough _ (L.S.two_le edge) (degrees i)
  exact ⟨V, inferInstance, T, L, hn, L.x, fun i _ => every i⟩

/-- For r = 5 only the exterior vertex z can contribute a remainder. -/
theorem rests_five {q : ℕ} (hq : 72 ≤ q) : Rests 5 q := by
  have enough (k : ℕ) (hk : 2 ≤ k) := (two_for_five hk).mpr
  obtain ⟨d, V, _, T, x, y, B, _, size, _, rest⟩ := WheelChain.all_orders hq
  refine ⟨V, inferInstance, T, B.tile, size, B.a, fun i ne => ?_⟩
  have residue := rest i ne
  exact enough _ (by omega) residue

/-- The three thresholds in the proof of Lemma 3.2. In particular,
q = 8 is possible in the even case while the first odd order is nine. -/
theorem triangulations_by_case {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5)
    (hq : (if r = 3 then 3 else if r = 4 then 8 else 72) ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), Nonempty (Sphere T) ∧ Fintype.card V = q ∧
      ∑ v, ((nbr T v).card - 2) / (r - 2) = (4 * q - 12) / (r - 2) := by
  apply Rests.sum_eq hr (by split_ifs at hq <;> omega)
  interval_cases r
  · exact rests_three (by simpa using hq)
  · exact rests_four (by simpa using hq)
  · exact rests_five (by simpa using hq)

/-- Lemma 3.2 for all q ≥ 72. -/
theorem triangulations {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 72 ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), Nonempty (Sphere T) ∧ Fintype.card V = q ∧
      ∑ v, ((nbr T v).card - 2) / (r - 2) = (4 * q - 12) / (r - 2) := by
  exact triangulations_by_case hr hr5 (by split_ifs <;> omega)

/-- Theorem 1.3 for r ≤ 5 and all q ≥ 72. The maximum is reached by parts that induce paths. -/
theorem few_contacts {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 72 ≤ q)
    (reduce : FromFour (contactCounts r q) ((4 * q - 12) / (r - 2)))
    (inequality : AllAllowed r q) :
    IsGreatest (contactCounts r q) ((4 * q - 12) / (r - 2)) ∧
      (4 * q - 12) / (r - 2) ∈ pathCounts r q := by
  have upper := first_expression hr reduce inequality
  obtain ⟨V, _, T, ⟨S⟩, hn, hs⟩ := triangulations hr hr5 hq
  obtain ⟨W, C, _, _, G, f, h1, h2, h3, h4, h5⟩ := split_vertices S hr
  obtain ⟨b, hb, hle⟩ : ∃ b ∈ pathCounts r q, (4 * q - 12) / (r - 2) ≤ b :=
    ⟨_, ⟨W, C, inferInstance, inferInstance, G, f, h1, h2, h3, h4.trans hn, rfl⟩, hs ▸ h5⟩
  have e := le_antisymm (upper b (pathCounts_sub r q hb)) hle
  subst e
  exact ⟨⟨pathCounts_sub r q hb, upper⟩, hb⟩

end SimpleGraph.Contacts
