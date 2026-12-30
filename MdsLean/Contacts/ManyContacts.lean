/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Gluing
import MdsLean.Contacts.Allowed
import MdsLean.Contacts.SixFaces
import MdsLean.Contacts.Marks
import MdsLean.Contacts.TubeBounds
import MdsLean.Contacts.WestWill
import MdsLean.Contacts.SixMaximum

/-!
# Theorem 1.3 for r ≥ 6 and the maximum for degrees

For r ≥ 6, the maximum for contacts and the maximum for degrees are both equal to the value in (1).
For r ≤ 5, the maximum for degrees is q.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- The values in (1) for r ≥ 6. -/
def values (r q : ℕ) : ℕ :=
  if r = 6 then 2 * (q / 2) - 4
  else if r ≤ 10 then (3 * q - 12) / (r - 3)
  else if r = 11 then (3 * q - 18) / 8
  else (2 * q - 16) / (r - 6)

/-- Theorem 2 of Grünbaum and Motzkin, in the form for triangulations
used in this paper. Four vertices have degree three. All others have
degree six. The order of the triangulation must be even. -/
theorem grunbaum_motzkin_even {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T)
    {s : ℕ} (profile : ThreeSix T s) : Even (Fintype.card V) := by
  obtain ⟨t, ht⟩ := (threeSix_necessary (s := s) ⟨V, inferInstance, T, ⟨S⟩, profile⟩).1
  have n := profile.size
  exact ⟨t + 2, by omega⟩

/-- In a triangulation with four remaining vertices, the degree lower bounds
six and three already add up to the total degree sum. -/
theorem threeSix_of_many {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T) (A : Finset V)
    (size : A.card + 4 = Fintype.card V) (high : ∀ x ∈ A, 6 ≤ (nbr T x).card) :
    ThreeSix T A.card := by
  have rest : Aᶜ.card = 4 := Nat.add_left_cancel ((card_add_card_compl A).trans size.symm)
  have low (x) (_ : x ∈ Aᶜ) : 3 ≤ (nbr T x).card := S.min_three (by omega) x
  have ha := sum_le_sum high
  have hb := sum_le_sum low
  have ca : (∑ _x ∈ A, (6 : ℕ)) = A.card * 6 := by rw [sum_const, smul_eq_mul]
  have cb : (∑ _x ∈ Aᶜ, (3 : ℕ)) = 4 * 3 := by rw [sum_const, smul_eq_mul, rest]
  -- The q − 4 selected vertices and the other four give a lower bound.
  have lower : 6 * (Fintype.card V - 4) + 4 * 3 ≤ ∑ v, (nbr T v).card := by
    rw [← sum_add_sum_compl A]
    omega
  have value : 6 * (Fintype.card V - 4) + 4 * 3 = 6 * Fintype.card V - 12 := by omega
  -- There are 3q − 6 edges, each counted twice by the degree sum.
  have total : (∑ v, (nbr T v).card) = 6 * Fintype.card V - 12 := by
    have counted := S.ordinary_degrees
    omega
  have tight := le_antisymm lower (total.trans value.symm).le
  clear lower total
  rw [← sum_add_sum_compl A] at tight
  -- No individual degree can exceed its lower bound.
  have ea := (sum_eq_sum_iff_of_le high).mp (by omega)
  have eb := (sum_eq_sum_iff_of_le low).mp (by omega)
  exact ⟨A, rfl, rest, fun x hx => (ea x hx).symm, fun x hx => (eb x (mem_compl.mpr hx)).symm⟩

/-- The degree obstruction used for odd orders. Completing the graph keeps
all the indicated neighbors, and Euler's identity gives the (3,6) profile.
The parity obstruction for this profile is proved in Parity.lean. -/
theorem six_degree_even {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsPlanar)
    (A : Finset V) (size : A.card + 4 = Fintype.card V)
    (high : ∀ x ∈ A, 6 ≤ (nbr G x).card) : Even (Fintype.card V) := by
  obtain ⟨H, sub, ⟨S⟩⟩ := plane_iff_isPlanar.mpr hG (by omega)
  have tall (x) (hx : x ∈ A) : 6 ≤ (nbr H x).card :=
    (high x hx).trans (card_le_card fun _ h => mem_nbr.mpr (sub (mem_nbr.mp h)))
  have profile := threeSix_of_many S A size tall
  exact grunbaum_motzkin_even S profile

/-- The consequence of Theorem 2 used before Lemma 3.5.
If more than q − 5 vertices had degree at least six, a choice of q − 4
of them would force the order to be even. -/
theorem odd_six_degrees {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsPlanar)
    (large : 9 ≤ Fintype.card V) (odd : Odd (Fintype.card V)) :
    (univ.filter fun x => 6 ≤ (nbr G x).card).card ≤ Fintype.card V - 5 := by
  by_contra h
  have enough : Fintype.card V - 4 ≤ (univ.filter fun x => 6 ≤ (nbr G x).card).card := by
    omega
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq enough
  have high (x) (hx : x ∈ A) := (mem_filter.mp (sub hx)).2
  exact Nat.not_even_iff_odd.mpr odd (six_degree_even hG A (by omega) high)

/-- All the displayed values for r ≥ 6 are at least four in the stated range. -/
theorem four_le_values {r q : ℕ} (hr : 6 ≤ r) (hq : max 88 (2 * r + 8) ≤ q) :
    4 ≤ values r q := by
  unfold values
  split_ifs
  · omega
  · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  · omega
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- Every proposed value in Theorem 1.3 is at least four. -/
theorem four_le_proposed {r q : ℕ} (hr : 3 ≤ r) (hq : max 88 (2 * r + 8) ≤ q) :
    4 ≤ (if r ≤ 5 then (4 * q - 12) / (r - 2) else values r q) := by
  split
  next h => exact four_le_first hr h (by omega)
  next h => exact four_le_values (by omega) hq

/-- Equality in the second expression forces even order. For odd q
the degree obstruction excludes the last possible value of m. -/
theorem six_allowed {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}
    {m q : ℕ} (hG : G.IsPlanar) (P : Parts G f) (order : Fintype.card C = q)
    (size : (heavy G f 6).card = m) (hm : 4 ≤ m) (second : 6 * m ≤ 3 * m + 3 * q - 12) :
    m ≤ 2 * (q / 2) - 4 := by
  have subtracted : 3 * m ≤ 3 * q - 12 := by omega
  clear second
  have basic : m ≤ q - 4 := by omega
  by_cases even : Even q
  · have even_value : 2 * (q / 2) - 4 = q - 4 := by
      obtain ⟨t, ht⟩ := even
      omega
    rw [even_value]
    exact basic
  have odd_value : 2 * (q / 2) - 4 = q - 5 := by
    obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp even
    omega
  rw [odd_value]
  have ne : m ≠ q - 4 := by
    intro eq
    obtain ⟨W, _, H, A, planar, card, num, high⟩ :=
      six_neighbors hG P (by omega) (heavy G f 6) (by omega) fun x hx => mem_heavy.mp hx
    -- Complete this very graph to a triangulation. Its minimum degree
    -- and degree sum force the profile of Theorem 2 of Grünbaum and Motzkin.
    have parity := six_degree_even planar A (by omega) high
    rw [card, order] at parity
    exact even parity
  have bound : m ≤ q - 5 := by omega
  exact bound

/-- Case 4. Counting the marks gives six edges in Y and the numerator 3q − 18. -/
theorem eleven_allowed {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}
    {m q : ℕ} (hG : G.IsPlanar) (P : Parts G f) (order : Fintype.card C = q)
    (size : (heavy G f 11).card = m) (hm : 4 ≤ m) (hq : 3 ≤ q) :
    m ≤ (3 * q - 18) / 8 := by
  have marks := eleven_contacts hG P (by omega) (heavy G f 11) (by omega) fun x hx => mem_heavy.mp hx
  rw [size, order] at marks
  have subtracted : 8 * m ≤ 3 * q - 18 := by omega
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 8), mul_comm m]
  exact subtracted

/-- Cases 2 to 5 of the proof of Theorem 1.3, in the order of the formula. -/
theorem many_upper {r q : ℕ} (hr : 6 ≤ r) (hq : max 88 (2 * r + 8) ≤ q)
    (reduce : FromFour (contactCounts r q) (values r q)) (inequality : AllAllowed r q) :
    ∀ m ∈ contactCounts r q, m ≤ values r q := by
  apply reduce
  intro m feasible hm
  have bound := inequality m feasible hm
  obtain ⟨V, C, _, _, G, f, hG, P, order, size⟩ := feasible
  change (heavy G f r).card = m at size
  -- Case 2. Equality in the second expression forces even order.
  by_cases h6 : r = 6
  · subst r
    rw [values, if_pos rfl]
    change m ≤ 2 * (q / 2) - 4
    have second := (le_min_iff.mp (le_min_iff.mp bound).2).1
    exact six_allowed hG P order size hm second
  -- Case 3. For seven through ten contacts, the second expression suffices.
  rw [values, if_neg h6]
  by_cases h10 : r ≤ 10
  · rw [if_pos h10]
    change m ≤ (3 * q - 12) / (r - 3)
    have second := (le_min_iff.mp (le_min_iff.mp bound).2).1
    have subtracted : (r - 3) * m ≤ 3 * q - 12 := by
      rw [Nat.sub_mul]
      omega
    have positive : 0 < r - 3 := by omega
    rw [Nat.le_div_iff_mul_le positive, mul_comm m]
    exact subtracted
  rw [if_neg h10]
  -- Case 4. Count marks to obtain the six edges in Y.
  by_cases h11 : r = 11
  · subst r
    rw [if_pos rfl]
    change m ≤ (3 * q - 18) / 8
    exact eleven_allowed hG P order size hm (by omega)
  -- Case 5. From twelve contacts onwards, use the third expression.
  have h12 : 12 ≤ r := by omega
  rw [if_neg h11]
  change m ≤ (2 * q - 16) / (r - 6)
  have third := (le_min_iff.mp (le_min_iff.mp bound).2).2
  have subtracted : (r - 6) * m ≤ 2 * q - 16 := by
    rw [Nat.sub_mul]
    omega
  have positive : 0 < r - 6 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 6 < 12) h12)
  rw [Nat.le_div_iff_mul_le positive, mul_comm m]
  exact subtracted

/-- Lower bounds from the degree examples. Only the constructions are
used here, independently of any upper bound on the number of contacts. -/
theorem degree_examples {r q : ℕ} (hr : 6 ≤ r) (hq : max 88 (2 * r + 8) ≤ q) :
    SingleHigh r q (values r q) := by
  by_cases h6 : r = 6
  · subst r
    have e : six q = values 6 q := by
      unfold six values
      rw [if_neg (by omega), if_pos rfl]
    exact e ▸ six_singleton q
  by_cases h12 : 12 ≤ r
  · rw [values, if_neg h6, if_neg (by omega), if_neg (by omega)]
    exact west_will h12 (by omega)
  have cases : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact seven_tubes (by omega)
  · exact eight_tubes (by omega)
  · exact nine_tubes (by omega)
  · exact ten_tubes (by omega)
  · exact eleven_tubes (by omega)

/-- Before Case 1. In Cases 2 to 5 the known degree constructions attain
the given values with singleton parts. It suffices to prove the upper bound. -/
theorem many_contacts {r q : ℕ} (hr : 6 ≤ r) (hq : max 88 (2 * r + 8) ≤ q) :
    (∀ m ∈ contactCounts r q, m ≤ values r q) →
    IsGreatest (contactCounts r q) (values r q) ∧ IsGreatest (degreeCounts r q) (values r q) := by
  have examples := degree_examples hr hq
  intro upper
  have degrees := mem_degreeCounts examples upper
  exact ⟨⟨degreeCounts_sub r q degrees, upper⟩, degrees, fun m hm => upper m (degreeCounts_sub r q hm)⟩

/-- For r = 6, the formula holds for all q ≥ 7, and for q ≤ 6 no vertex has six contacts. -/
theorem six_all (q : ℕ) :
    IsGreatest (contactCounts 6 q) (if q ≤ 6 then 0 else 2 * (q / 2) - 4) := by
  change IsGreatest _ (six q)
  have upper : ∀ m ∈ contactCounts 6 q, m ≤ six q := by
    rintro m ⟨V, C, _, _, G, f, hG, P, order, size⟩
    change (heavy G f 6).card = m at size
    by_cases small : q ≤ 6
    · rw [heavy_empty (by omega : Fintype.card C ≤ 6), card_empty] at size
      omega
    rw [six, if_neg small]
    by_cases four : 4 ≤ m
    · have bound := allowed (r := 6) hG P order size (by omega) four
      exact six_allowed hG P order size four (le_min_iff.mp (le_min_iff.mp bound).2).1
    -- At q = 7 even three such vertices would violate the third bound.
    by_cases three : 3 ≤ m
    · have bound := (heavy_sum_le G f 6).trans
        (sums_upper hG P (heavy G f 6) (by omega) (by omega))
      omega
    omega
  exact ⟨degreeCounts_sub 6 q (mem_degreeCounts (six_singleton q) upper), upper⟩

/-! ### All degrees can be at least five -/

/-- A triangulation of the sphere on n vertices with a chosen face, in which all degrees are at
least five. -/
def FiveMin (n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : Tile G),
    (∀ i, 5 ≤ (nbr G i).card) ∧ Fintype.card W = n

/-- We remove a face from each triangulation and identify the two boundaries. -/
theorem FiveMin.glue {n m : ℕ} (A : FiveMin n) (B : FiveMin (m + 3)) : FiveMin (n + m) := by
  obtain ⟨W, _, G, L, hl, hn⟩ := A
  obtain ⟨Z, _, H, R, hr, hm⟩ := B
  obtain ⟨M, _, U, f, g, J⟩ := (L.match_faces R).glue
  refine ⟨M, inferInstance, U, ⟨J.sphere, f L.x, f L.y, J.edge L.edge⟩, ?_, ?_⟩
  · have both (i : W) (u : Z) (h : f i = g u) : 5 ≤ (nbr U (f i)).card := by
      have h1 := J.on_degree h
      have h2 := hl i
      have h3 := hr u
      omega
    intro z
    rcases J.seam.cover z with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · by_cases hi : i ∈ L.disk.rim
      · obtain ⟨u, hu⟩ := (J.seam.domain i).mp hi
        exact both i u hu
      · rw [J.off_degree hi]
        exact hl i
    · by_cases hu : u ∈ R.disk.rim
      · obtain ⟨i, hi⟩ := (J.seam.range u).mp hu
        rw [hi]
        exact both i u hi.symm
      · rw [J.swap.off_degree hu]
        exact hr u
  · have hh := J.seam.size
    rw [show L.disk.rim = L.corners from rfl, L.card] at hh
    omega

theorem FiveMin.ring {n : ℕ} {R : Fin n → List (Fin n)} (H : RingCode.Valid R) (x y : Fin n)
    (h : y ∈ R x) (h5 : ∀ i, 5 ≤ (R i).length) : FiveMin n :=
  ⟨Fin n, inferInstance, H.graph, ⟨H.sphere, x, y, h⟩, fun i => by rw [H.degree]; exact h5 i,
    Fintype.card_fin n⟩

theorem fiveMin12 : FiveMin 12 :=
  FiveMin.ring Layers.valid12 1 2 (by decide) (by decide +kernel)

theorem fiveMin14 : FiveMin 14 :=
  FiveMin.ring Layers.valid14 1 2 (by decide) (by decide +kernel)

theorem fiveMin18 : FiveMin 18 :=
  FiveMin.ring Layers.valid18 1 2 (by decide) (by decide +kernel)

theorem FiveMin.glues {n m : ℕ} (B : FiveMin (m + 3)) (A : FiveMin n) (j : ℕ) :
    FiveMin (n + j * m) := by
  induction j with
  | zero => simpa using A
  | succ j ih =>
    have := ih.glue B
    rwa [show n + j * m + m = n + (j + 1) * m by ring] at this

/-- The result of Grünbaum and Motzkin that is used after Theorem 1.3. -/
theorem fiveMin_all {q : ℕ} (hq : 88 ≤ q) : FiveMin q := by
  obtain ⟨a, b, c, h⟩ : ∃ a b c, q = 12 + a * 9 + b * 11 + c * 15 := by
    have h : q % 9 < 9 := Nat.mod_lt _ (by decide)
    have e := Nat.div_add_mod q 9
    interval_cases h9 : q % 9
    · exact ⟨q / 9 - 3, 0, 1, by omega⟩
    · exact ⟨q / 9 - 7, 2, 2, by omega⟩
    · exact ⟨q / 9 - 4, 1, 1, by omega⟩
    · exact ⟨q / 9 - 1, 0, 0, by omega⟩
    · exact ⟨q / 9 - 5, 2, 1, by omega⟩
    · exact ⟨q / 9 - 2, 1, 0, by omega⟩
    · exact ⟨q / 9 - 6, 3, 1, by omega⟩
    · exact ⟨q / 9 - 3, 2, 0, by omega⟩
    · exact ⟨q / 9 - 5, 1, 2, by omega⟩
  have h1 := FiveMin.glues (m := 9) fiveMin12 fiveMin12 a
  have h2 := FiveMin.glues (m := 11) fiveMin14 h1 b
  have h3 := FiveMin.glues (m := 15) fiveMin18 h2 c
  rwa [← h] at h3

/-- For r ≤ 5, the maximum for degrees is q. -/
theorem degrees_small {r q : ℕ} (hr : r ≤ 5) (hq : 88 ≤ q) : IsGreatest (degreeCounts r q) q := by
  constructor
  · obtain ⟨W, _, G, L, hl, hn⟩ := fiveMin_all hq
    refine ⟨W, inferInstance, G, L.S.plane.isPlanar, hn, ?_⟩
    rw [filter_true_of_mem fun x _ => hr.trans (hl x), card_univ, hn]
  · rintro b ⟨V, _, G, _, h2, rfl⟩
    exact (card_le_univ _).trans h2.le

end SimpleGraph.Contacts
