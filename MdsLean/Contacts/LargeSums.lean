/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts
import MdsLean.Contacts.WestWill

/-!
# Corollary 2.5. The sum of all large numbers of contacts

For q > r ≥ 12, the largest sum of all numbers of contacts that are at least r is equal to the
largest sum of all degrees that are at least r. The upper bound follows from Theorem 1.2. The
examples are those of West and Will. The files Twelve.lean and WestWill.lean only show that the
chosen vertices have degree at least r. Here we repeat the insertions and also keep the sum of
the degrees.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- The sums of all numbers of contacts that are at least r, over all planar graphs and all their
connected partitions into q parts. -/
def largeContactSums (r q : ℕ) : Set ℕ :=
  {s | ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (G : SimpleGraph V) (f : V → C),
    G.IsPlanar ∧ Parts G f ∧ Fintype.card C = q ∧ ∑ x with r ≤ k G f x, k G f x = s}

/-- The sums of all degrees that are at least r in planar graphs on q vertices. -/
def largeDegreeSums (r q : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.IsPlanar ∧ Fintype.card V = q ∧
    ∑ x with r ≤ (nbr G x).card, (nbr G x).card = s}

/-- If the parts are single vertices, then contacts are degrees. -/
theorem largeDegreeSums_sub (r q : ℕ) : largeDegreeSums r q ⊆ largeContactSums r q := by
  rintro s ⟨V, _, G, h1, h2, h3⟩
  exact ⟨V, V, inferInstance, inferInstance, G, id, h1, singleton_parts G, h2,
    by simpa only [k_id] using h3⟩

/-- The upper bound. If a ≥ 3 vertices have at least r contacts, then ra ≤ 6a + 2q - 16 by
Theorem 1.2. -/
theorem large_upper {r q s : ℕ} (hr : 12 ≤ r) (hq : r < q) (hs : s ∈ largeContactSums r q) :
    s ≤ max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6))) := by
  obtain ⟨V, C, _, _, G, f, hG, P, rfl, rfl⟩ := hs
  change (∑ x ∈ heavy G f r, k G f x) ≤ _
  by_cases ha : (heavy G f r).card ≤ 2
  · have h1 : (∑ x ∈ heavy G f r, k G f x) ≤ (heavy G f r).card * (Fintype.card C - 1) := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x _ => by have := k_le_labels G f x; omega
    have h2 := Nat.mul_le_mul_right (Fintype.card C - 1) ha
    omega
  · have h2 := heavy_sum_le G f r
    have h1 := sums_upper hG P (heavy G f r) (by omega) (by omega)
    have h3 : (heavy G f r).card ≤ (2 * Fintype.card C - 16) / (r - 6) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_sub, mul_comm _ r]
      omega
    omega

/-! ### Insertions with a known sum of the increments -/

/-- As in Boost.lean, we insert m new vertices along edges of G, and the degree of every old vertex
i increases by at least d i. Each new vertex is adjacent to both ends of its edge, so there are
lower bounds e i ≥ d i for the increments with the sum 2m. -/
def Gain {W : Type} [Fintype W] (G : SimpleGraph W) (m : ℕ) (d : W → ℕ) : Prop :=
  ∃ e : W → ℕ, (∀ i, d i ≤ e i) ∧ ∑ i, e i = 2 * m ∧ Boost G m e

namespace Gain

section Edges

variable {W : Type} [Fintype W] {G : SimpleGraph W} {m n : ℕ} {d e : W → ℕ} {x y : W}

theorem add (h : Gain G m d) (k : Gain G n e) : Gain G (m + n) (fun i => d i + e i) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain ⟨b, k1, k2, k3⟩ := k
  refine ⟨fun i => a i + b i, fun i => Nat.add_le_add (h1 i) (k1 i), ?_, h3.add k3⟩
  rw [sum_add_distrib, h2, k2, Nat.mul_add]

theorem lower (h : Gain G m d) (he : ∀ i, e i ≤ d i) : Gain G m e := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, fun i => (he i).trans (h1 i), h2, h3⟩

theorem repeat_edge (h : G.Adj x y) (m : ℕ) :
    Gain G m (fun i => if i = x ∨ i = y then m else 0) := by
  refine ⟨_, fun _ => le_rfl, ?_, Boost.repeat_edge h m⟩
  have hc : (univ.filter fun i => i = x ∨ i = y) = {x, y} := by ext; simp
  rw [← sum_filter, hc, sum_pair h.ne, two_mul]

end Edges

section Path

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : West.cube n ≤ G)
include h

theorem along {a b : ℕ} (hab : a < b) (hb : b < n) (hd : b ≤ a + 3) (m : ℕ) :
    Gain G m (fun i => if i.val = a ∨ i.val = b then m else 0) := by
  let x : Fin n := ⟨a, hab.trans hb⟩
  let y : Fin n := ⟨b, hb⟩
  have he : G.Adj x y := h ⟨fun e => hab.ne (congrArg Fin.val e),
    by change a ≤ b + 3; omega, hd⟩
  apply (repeat_edge he m).lower
  intro i
  simp only [Fin.ext_iff, x, y, le_refl]

/-- Six insertions at each end of the path. -/
theorem ends (hn : 3 ≤ n) : Gain G 12 (fun i => 2 * (3 - i.val) + 2 * (i.val + 4 - n)) := by
  have h1 := along h (show 0 < 1 by decide) (by omega) (by omega) 4
  have h2 := along h (show 0 < 2 by decide) (by omega) (by omega) 2
  have h3 := along h (show n - 2 < n - 1 by omega) (by omega) (by omega) 4
  have h4 := along h (show n - 3 < n - 1 by omega) (by omega) (by omega) 2
  exact ((h1.add h2).add (h3.add h4)).lower fun i => by split_ifs <;> omega

theorem triple (hn : 3 ≤ n) (k : ℕ) :
    Gain G ((k * 3 + 1) / 2) (fun i => if i.val < 3 then k else 0) := by
  have ha := along h (show 0 < 1 by decide) (by omega) (by omega) ((k + 1) / 2)
  have hb := along h (show 1 < 2 by decide) (by omega) (by omega) ((k + 1) / 2)
  have hc := along h (show 0 < 2 by decide) (by omega) (by omega) (k / 2)
  rw [show (k * 3 + 1) / 2 = (k + 1) / 2 + (k + 1) / 2 + k / 2 by
    have : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
    rcases this with e | e <;> omega]
  exact ((ha.add hb).add hc).lower fun i => by split_ifs <;> omega

/-- The first m vertices are divided into pairs and at most one triple. -/
theorem pairs (k : ℕ) {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ n) :
    Gain G ((k * m + 1) / 2) (fun i => if i.val < m then k else 0) := by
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

end Path

end Gain

/-! ### The examples -/

/-- The examples of West and Will with m chosen vertices. Their degrees are at least r, and the
sum of the lower bounds d i is 6m + 2q - 16. -/
theorem west_will_sum {r q m : ℕ} (hr : 12 ≤ r) (hm : 3 ≤ m) (h : m * (r - 6) ≤ 2 * q - 16) :
    ∃ (G : SimpleGraph (Fin m)) (d : Fin m → ℕ), Expanded G q d ∧ (∀ i, r ≤ d i) ∧
      (∑ i, d i) + 16 = 6 * m + 2 * q := by
  have e : m * (r - 6) = (r - 12) * m + 6 * m := by
    rw [mul_comm m, ← Nat.add_mul, show r - 12 + 6 = r - 6 by omega]
  obtain ⟨t, ht⟩ : ∃ t, 3 * m + 8 + ((r - 12) * m + 1) / 2 + t = q :=
    ⟨q - (3 * m + 8 + ((r - 12) * m + 1) / 2), by omega⟩
  obtain ⟨G, hg, ⟨S⟩⟩ := West.base hm
  have h0 := S.double_degrees
  have h1 := S.size
  rw [Fintype.card_fin] at h0 h1
  obtain ⟨d, h2, h3, h4⟩ :=
    ((Gain.ends hg hm).add (Gain.pairs hg (r - 12) (m := m) (by omega) le_rfl)).add
      (Gain.along hg (show 0 < 1 by decide) (by omega) (by omega) t)
  have h5 := h4 _ _ h0
  rw [show 3 * m - 4 + (12 + ((r - 12) * m + 1) / 2 + t) = q by omega] at h5
  refine ⟨G, _, h5, fun i => ?_, ?_⟩
  · have h6 := West.span hg i
    have h7 := h2 i
    simp only [i.isLt, if_true] at h7
    omega
  · rw [sum_add_distrib, ← mul_sum, h3]
    omega

/-- If the vertices of a set A have degree at least r, then the sum of their degrees is a lower
bound for the sum of all degrees that are at least r. -/
theorem exists_large {V : Type} [Fintype V] {G : SimpleGraph V} {r q : ℕ} (hG : G.IsPlanar)
    (hc : Fintype.card V = q) {A : Finset V} (hA : ∀ i ∈ A, r ≤ (nbr G i).card) :
    ∃ s ∈ largeDegreeSums r q, ∑ i ∈ A, (nbr G i).card ≤ s :=
  ⟨_, ⟨V, inferInstance, G, hG, hc, rfl⟩,
    sum_le_sum_of_subset fun i hi => mem_filter.mpr ⟨mem_univ i, hA i hi⟩⟩

/-- The lower bound. If there are fewer than three vertices in the examples of West and Will, then
two vertices of degree q - 1 are better. -/
theorem large_lower {r q : ℕ} (hr : 12 ≤ r) (hq : r < q) : ∃ s ∈ largeDegreeSums r q,
    max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6))) ≤ s := by
  by_cases hm : 3 ≤ (2 * q - 16) / (r - 6)
  · obtain ⟨G, d, ⟨Z, _, U, S, f, hf, _, hc, h⟩, hd, hs⟩ :=
      west_will_sum hr hm (Nat.div_mul_le_self _ _)
    obtain ⟨s, h1, h2⟩ := exists_large (r := r) (A := univ.image f) S.plane.isPlanar hc
      fun z hz => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        exact (hd i).trans (h i)
    rw [sum_image hf.injOn] at h2
    have h3 : (∑ i, d i) ≤ ∑ i, (nbr U (f i)).card := sum_le_sum fun i _ => h i
    exact ⟨s, h1, by omega⟩
  · obtain ⟨W, _, U, A, hc, hx, hy⟩ := stacked (show 3 ≤ q by omega)
    obtain ⟨s, h1, h2⟩ := exists_large (r := r) (A := {A.x, A.y}) A.S.plane.isPlanar hc
      fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · omega
        · rw [mem_singleton.mp hz]
          omega
    rw [sum_pair A.edge.ne] at h2
    exact ⟨s, h1, by omega⟩

/-- Corollary 2.5 with the value of both maxima. For degrees, this is Theorem 3.2 of West and
Will. -/
theorem large_sums {r q : ℕ} (hr : 12 ≤ r) (hq : r < q) :
    IsGreatest (largeContactSums r q)
      (max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6)))) ∧
    IsGreatest (largeDegreeSums r q)
      (max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6)))) := by
  have singletons := largeDegreeSums_sub r q
  have upper : ∀ s ∈ largeContactSums r q,
      s ≤ max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6))) :=
    fun _ h => large_upper hr hq h
  obtain ⟨s, degree, lower⟩ := large_lower hr hq
  obtain rfl := le_antisymm lower (upper s (singletons degree))
  exact ⟨⟨singletons degree, upper⟩, degree, fun t h => upper t (singletons h)⟩

end SimpleGraph.Contacts
