/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Coefficients
import MdsLean.Contacts.ManyContacts

/-!
# Consequences in the introduction

Apply the bounds to the vertices outside the set of centers. For m ≥ q
compare the first expression for consecutive m. For r ≤ 5 compare the
number of high-contact vertices to the degree maximum. Finally divide the
sum bound by the order of the graph and identify the two exclusions in
the cited coloring theorem.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

/-- The first expression also bounds the sum for sets of size zero,
one or two when there are at least three parts. -/
theorem first_all_sizes (hG : G.IsPlanar) (P : Parts G f) (hq : 3 ≤ Fintype.card C)
    (X : Finset V) :
    (∑ x ∈ X, k G f x) + 12 ≤ 2 * X.card + 4 * Fintype.card C := by
  by_cases large : 3 ≤ X.card
  · have := sums_upper hG P X large hq
    omega
  have small : (∑ x ∈ X, k G f x) ≤ X.card * (Fintype.card C - 1) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => by have := k_le_labels G f x; omega
  have cases : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 := by omega
  rcases cases with eq | eq | eq <;> rw [eq] at small ⊢ <;> omega

/-- For noncenters use the same sum bound. The set of noncenters
with six contacts has at least six times as many contacts as vertices. -/
theorem noncenters {D : Finset V} (hG : G.IsPlanar) (hq : 3 ≤ D.card) (c : V → V)
    (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v) (h2 : ∀ v ∉ D, G.Adj v (c v)) :
    let a := fun v => (⟨c v, hc v⟩ : D)
    (∀ X : Finset V, Disjoint X D → (∑ x ∈ X, k G a x) + 12 ≤ 2 * X.card + 4 * D.card) ∧
      (Dᶜ.filter fun x => 6 ≤ k G a x).card < D.card := by
  let a := fun v => (⟨c v, hc v⟩ : D)
  have P : Parts G a := (dominating hG (card_pos.mp (by omega)) c hc h1 h2).1
  have bound (X : Finset V) :
      (∑ x ∈ X, k G a x) + 12 ≤ 2 * X.card + 4 * D.card := by
    have := first_all_sizes hG P (by rw [Fintype.card_coe]; exact hq) X
    rwa [Fintype.card_coe] at this
  refine ⟨fun X _ => bound X, ?_⟩
  let X := Dᶜ.filter fun x => 6 ≤ k G a x
  have lower : 6 * X.card ≤ ∑ x ∈ X, k G a x := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hx => (mem_filter.mp hx).2
  change X.card < D.card
  have := bound X
  omega

/-- Starting at m = q, increasing the size of the selected set by
one increases the maximum by exactly two. -/
theorem two_more {m q : ℕ} (hm : q ≤ m) (hq : 3 ≤ q) :
    IsGreatest (contactSums m q) (2 * m + 4 * q - 12) ∧
    IsGreatest (contactSums (m + 1) q) ((2 * m + 4 * q - 12) + 2) := by
  have first {a : ℕ} (ha : q ≤ a) : IsGreatest (contactSums a q) (2 * a + 4 * q - 12) := by
    refine ⟨first_attained ha hq, ?_⟩
    intro b hb
    exact ((sums_greatest (hq.trans ha) hq).2 hb).trans (min_le_left _ _)
  rw [show 2 * m + 4 * q - 12 + 2 = 2 * (m + 1) + 4 * q - 12 by omega]
  exact ⟨first hm, first (by omega)⟩

/-- For r = 3, 4, 5 the contact maximum exceeds the degree maximum q
and is attained by parts that induce paths. -/
theorem more_than_degrees {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 88 ≤ q) :
    IsGreatest (degreeCounts r q) q ∧
      IsGreatest (pathCounts r q) ((4 * q - 12) / (r - 2)) ∧ q < (4 * q - 12) / (r - 2) := by
  obtain ⟨maximum, attained⟩ := few_contacts hr hr5 (show 72 ≤ q by omega)
    (enough_from_four _ (four_le_first hr hr5 (by omega))) (all_allowed (by omega))
  refine ⟨degrees_small hr5 hq, ⟨attained, fun _ h => maximum.2 (pathCounts_sub r q h)⟩, ?_⟩
  interval_cases r <;> omega

/-- The average bound from a total on all vertices. -/
theorem contacts_per_vertex (G : SimpleGraph V) (f : V → C) (s c : ℕ)
    (hn : 0 < Fintype.card V)
    (h : (∑ x, k G f x) ≤ s * Fintype.card V + c * Fintype.card C) :
    ((∑ x, k G f x : ℕ) : ℝ) / Fintype.card V ≤
      s + c * ((Fintype.card C : ℝ) / Fintype.card V) := by
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have bound : ((∑ x, k G f x : ℕ) : ℝ) ≤
      (s : ℝ) * Fintype.card V + (c : ℝ) * Fintype.card C := by exact_mod_cast h
  apply (div_le_iff₀ pos).mpr
  rw [add_mul, mul_assoc (c : ℝ), div_mul_cancel₀ _ pos.ne']
  exact bound

/-- All vertices together give the average bound for planar graphs. -/
theorem planar_average (hG : G.IsPlanar) (P : Parts G f) (hn : 0 < Fintype.card V) :
    ((∑ x, k G f x : ℕ) : ℝ) / Fintype.card V ≤
      2 + 4 * ((Fintype.card C : ℝ) / Fintype.card V) := by
  have h := planar_four hG P univ
  rw [card_univ] at h
  simpa using contacts_per_vertex G f 2 4 hn h

/-- After Corollary 4.4 the coefficient on the order of the graph is
s = t − 3. The other term is proportional to the fraction of parts. -/
theorem minor_average (s : ℕ) :
    ∃ c : ℕ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      G.IsKMinorFree (s + 3) → Parts G f → 0 < Fintype.card V →
        ((∑ x, k G f x : ℕ) : ℝ) / Fintype.card V ≤
          s + c * ((Fintype.card C : ℝ) / Fintype.card V) := by
  obtain ⟨c, bound⟩ := (minor_coefficient s).1
  refine ⟨c, fun V C _ _ G f hG P hn => ?_⟩
  have h := bound V C G f hG P univ
  rw [card_univ] at h
  exact contacts_per_vertex G f s c hn h

/-- The right hand side of the cited Theorem 1.5, with t − 1
independent vertices joined to the whole path. -/
def ColoringExclusions (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (t : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ¬ F _ (completeBipartiteGraph (Fin t) (Fin n)) ∧
    ¬ F _ (joined (⊥ : SimpleGraph (Fin (t - 1))) (pathGraph n))

/-- Substitution t = s + 2 turns the two excluded graphs into those
in Theorem 1.4c). The coloring theorem is proved separately in DvorakNorin.lean. -/
theorem coloring_condition {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (s : ℕ) :
    (LinearContacts F s ↔ ColoringExclusions F (s + 2)) ∧
    (FewVertices F s ↔ ColoringExclusions F (s + 2)) := by
  have match_families : ColoringExclusions F (s + 2) ↔ WithoutBoth F s := Iff.rfl
  rw [match_families]
  have h := paper_closed_classes hF s
  exact ⟨h.out 0 2, h.out 1 2⟩

end SimpleGraph.Contacts
