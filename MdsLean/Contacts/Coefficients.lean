/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts
import MdsLean.Contacts.ClassCounting
import MdsLean.Contacts.MinorExamples
import MdsLean.Contacts.FanExamples
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# The best coefficients

Corollary 4.4 and the constant for planar graphs in the discussion of the open problem.
Theorem 1.4 is proved in ClassCounting.lean.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

/-! ### Planar graphs -/

/-- Planar graphs and s = 2. The constant four is large enough. -/
theorem planar_four (hG : G.IsPlanar) (P : Parts G f) (X : Finset V) :
    (∑ x ∈ X, k G f x) ≤ 2 * X.card + 4 * Fintype.card C := by
  by_cases h : 3 ≤ X.card ∧ 3 ≤ Fintype.card C
  · have := sums_upper hG P X h.1 h.2
    omega
  have h1 : (∑ x ∈ X, k G f x) ≤ X.card * (Fintype.card C - 1) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => by have := k_le_labels G f x; omega
  rcases not_and_or.mp h with h | h
  · have h2 : X.card * (Fintype.card C - 1) ≤ 2 * (Fintype.card C - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have h2 : X.card * (Fintype.card C - 1) ≤ X.card * 1 := Nat.mul_le_mul_left _ (by omega)
    omega

/-- For every m ≥ q ≥ 3 the first term of Theorem 1.2 is attained. -/
theorem first_attained {m q : ℕ} (hm : q ≤ m) (hq : 3 ≤ q) :
    2 * m + 4 * q - 12 ∈ contactSums m q := by
  have eq : min (2 * m + 4 * q - 12) (min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16)) =
      2 * m + 4 * q - 12 := by omega
  rw [← eq]
  exact (sums_greatest (hq.trans hm) hq).1

/-- The constant in the inequality may be real. Take m = q arbitrarily
large in the first expression. Then (4 − c)q ≤ 12 forces c ≥ 4. -/
theorem planar_constant_real (c : ℝ) : (∀ (V C : Type) [Fintype V] [Fintype C]
    (G : SimpleGraph V) (f : V → C), G.IsPlanar → Parts G f → ∀ X : Finset V,
      ((∑ x ∈ X, k G f x : ℕ) : ℝ) ≤ 2 * X.card + c * Fintype.card C) ↔ 4 ≤ c := by
  constructor
  · intro h
    by_contra! less
    have pos : 0 < 4 - c := sub_pos.mpr less
    obtain ⟨a, ha⟩ := exists_nat_gt (12 / (4 - c))
    let q := a + 3
    have hq : 3 ≤ q := by unfold q; omega
    have big : 12 < (q : ℝ) * (4 - c) := by
      apply (div_lt_iff₀ pos).mp
      exact ha.trans_le (Nat.cast_le.mpr (by unfold q; omega))
    obtain ⟨V, C, _, _, G, f, X, hG, P, hC, hX, hk⟩ := first_attained (le_refl q) hq
    have small := h V C G f hG P X
    rw [hC, hX, hk, Nat.cast_sub (show 12 ≤ 2 * q + 4 * q by omega)] at small
    push_cast at small
    linarith
  intro hc V C _ _ G f hG P X
  have h : ((∑ x ∈ X, k G f x : ℕ) : ℝ) ≤ 2 * X.card + 4 * (Fintype.card C : ℝ) := by
    exact_mod_cast planar_four hG P X
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) _)

/-- The same optimal constant if only natural coefficients are allowed. -/
theorem planar_constant (c : ℕ) : (∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V)
    (f : V → C), G.IsPlanar → Parts G f → ∀ X : Finset V,
      (∑ x ∈ X, k G f x) ≤ 2 * X.card + c * Fintype.card C) ↔ 4 ≤ c := by
  constructor
  · intro h
    have h' : (4 : ℝ) ≤ c := by
      apply (planar_constant_real c).mp
      intro V C _ _ G f hG P X
      exact_mod_cast h V C G f hG P X
    exact_mod_cast h'
  intro hc V C _ _ G f hG P X
  exact (planar_four hG P X).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)

/-- The graphs K₄,₃ and I₃ ∨ P₃ are not planar. -/
theorem not_planar : ¬ (completeBipartiteGraph (Fin 4) (Fin 3)).IsPlanar ∧
    ¬ (fanGraph 2 3).IsPlanar := by
  constructor
  · intro h
    refine h.2 (minor_of_map (φ := Sum.map (Fin.castLE (by omega)) id)
      (Sum.map_injective.mpr ⟨Fin.castLE_injective _, Function.injective_id⟩) ?_)
    rintro (i | i) (j | j) hij <;> simp_all
  · intro h
    refine h.2 (minor_of_map (φ := id) Function.injective_id ?_)
    rintro (i | i) (j | j) hij
    · simp at hij
    · exact trivial
    · exact trivial
    · simp at hij

/-- Statement c) holds for s = 2 with n = 3. The second family
rules out first s = 1 and then s = 0. -/
theorem planar_without : IsLeast {s | WithoutBoth (fun _ _ G => G.IsPlanar) s} 2 := by
  have two : WithoutBoth (fun _ _ G => G.IsPlanar) 2 := ⟨3, by decide, not_planar⟩
  have one : ¬ WithoutBoth (fun _ _ G => G.IsPlanar) 1 := by
    rintro ⟨n, _, _, noFan⟩
    exact noFan (fan_planar n)
  have zero : ¬ WithoutBoth (fun _ _ G => G.IsPlanar) 0 := by
    rintro ⟨n, _, _, noFan⟩
    exact noFan (fan_planar_of_le (by decide) n)
  refine ⟨two, ?_⟩
  intro s hs
  by_contra! h
  rcases (show s = 1 ∨ s = 0 by omega) with rfl | rfl
  · exact one hs
  · exact zero hs

/-! ### Other classes -/

/-- Let t = s + 3. Contracting t − 2 disjoint edges shows that both
graphs are excluded for every n ≥ t. -/
theorem excluded_families {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) {s : ℕ} (hK : ¬ F _ (completeGraph (Fin (s + 3))))
    {n : ℕ} (hn : s + 3 ≤ n) :
    ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)) ∧ ¬ F _ (fanGraph s n) := by
  have first := bipartite_contractions hn
  have second := fan_contractions hn
  exact ⟨fun h => hK (hF _ _ _ _ h first), fun h => hK (hF _ _ _ _ h second)⟩

/-- Use n = t to obtain statement c) for s = t − 3. -/
theorem without_of_complete {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) {s : ℕ} (hK : ¬ F _ (completeGraph (Fin (s + 3)))) :
    WithoutBoth F s :=
  ⟨s + 3, by omega, excluded_families hF hK le_rfl⟩

/-- Every proper class closed under minors omits a complete graph.
Thus statement c) holds for some s and admits a least s. -/
theorem smallest_without {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ F V G) :
    ∃ s, IsLeast {u | WithoutBoth F u} s := by
  obtain ⟨V, _, G, hG⟩ := h
  have hK : ¬ F _ (completeGraph (Fin (Fintype.card V + 3))) := by
    intro hK
    let φ : V → Fin (Fintype.card V + 3) := fun v =>
      Fin.castLE (Nat.le_add_right _ 3) (Fintype.equivFin V v)
    have hφ : Function.Injective φ := fun a b h =>
      (Fintype.equivFin V).injective (Fin.castLE_injective _ h)
    exact hG (hF _ _ _ _ hK (minor_of_map hφ fun a b hab h => hab.ne (hφ h)))
  have key : ∃ s, WithoutBoth F s := ⟨Fintype.card V, without_of_complete hF hK⟩
  exact ⟨Nat.find key, Nat.find_spec key, fun _ hu => Nat.find_min' key hu⟩

/-- For K_t-minor-free graphs, with t = s + 3, statement c) fails
for every smaller coefficient. The first graph belongs to the class
for every n by the branch-set argument in K_{t−2,n}. -/
theorem minor_without (s : ℕ) :
    IsLeast {u | WithoutBoth (fun _ _ G => G.IsKMinorFree (s + 3)) u} s := by
  have closed := minorClosed_complete (s + 3)
  refine ⟨without_of_complete closed (fun h => h (IsMinor.refl _)), ?_⟩
  intro u hu
  by_contra! less
  have every (n : ℕ) := bipartite_smaller less n
  obtain ⟨n, _, noBiclique, _⟩ := hu
  exact noBiclique (every n)

/-- Transfer the minimum in c) to the integer version of a)
for the additional statements about integer coefficients. -/
theorem least_linear {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) {s : ℕ} (H : IsLeast {u | WithoutBoth F u} s) :
    LinearContacts F s ∧ ∀ u < s, ¬ LinearContacts F u := by
  have same (u : ℕ) : LinearContacts F u ↔ WithoutBoth F u :=
    (paper_closed_classes hF u).out 0 2
  exact ⟨(same s).mpr H.1, fun u hu h => hu.not_ge (H.2 ((same u).mp h))⟩

theorem planar_coefficient : LinearContacts (fun _ _ G => G.IsPlanar) 2 ∧
    ∀ s < 2, ¬ LinearContacts (fun _ _ G => G.IsPlanar) s :=
  least_linear planar_minorClosed planar_without

theorem smallest_coefficient {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ F V G) :
    ∃ s, LinearContacts F s ∧ ∀ t < s, ¬ LinearContacts F t := by
  obtain ⟨s, hs⟩ := smallest_without hF h
  exact ⟨s, least_linear hF hs⟩

theorem minor_coefficient (s : ℕ) :
    LinearContacts (fun _ _ G => G.IsKMinorFree (s + 3)) s ∧
      ∀ u < s, ¬ LinearContacts (fun _ _ G => G.IsKMinorFree (s + 3)) u :=
  least_linear (minorClosed_complete (s + 3)) (minor_without s)

/-- A constant for the coefficient s bounds the sum of all degrees by (s + c)|V(G)|. -/
theorem constant_lower {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {s c : ℕ}
    (h : ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      F V G → Parts G f → ∀ X : Finset V, ∑ x ∈ X, k G f x ≤ s * X.card + c * Fintype.card C)
    (hG : F V G) : (∑ x, (nbr G x).card) ≤ (s + c) * Fintype.card V := by
  have h1 := h V V G id hG (singleton_parts G) univ
  simp_rw [k_id] at h1
  rw [card_univ] at h1
  rwa [add_mul]

/-- An additional consequence of Lemma 4.3. Bound the total excess on the
vertices counted there by the number of edges from them to A. -/
theorem outside_bound {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} (hF : MinorClosed F)
    {s n : ℕ} (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)))
    (h2 : ¬ F _ (fanGraph s n)) :
    ∃ c' : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A : Finset V), F V G →
      (G.induce ((Aᶜ : Finset V) : Set V)).Preconnected →
        (∑ x ∈ Aᶜ, ((nbr G x ∩ A).card - s)) ≤ c' * A.card := by
  obtain ⟨c', d, outside, _, bound⟩ := outside_density hF h1 h2
  refine ⟨d * (c' + 1), fun V _ G A hG hA => ?_⟩
  let R := Aᶜ.filter fun x => s < (nbr G x ∩ A).card
  have disj : Disjoint R A :=
    Finset.disjoint_left.mpr fun _ hx => mem_compl.mp (mem_filter.mp hx).1
  have sub : R ⊆ Aᶜ := filter_subset _ _
  have small : R.card ≤ c' * A.card := outside _ G A hG hA
  calc
    (∑ x ∈ Aᶜ, ((nbr G x ∩ A).card - s)) = ∑ x ∈ R, ((nbr G x ∩ A).card - s) := by
      refine (sum_subset sub ?_).symm
      intro x hx hn
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx, h⟩))
    _ ≤ arcs G R A := by
      refine sum_le_sum fun x _ => (Nat.sub_le _ _).trans (le_of_eq ?_)
      exact congrArg Finset.card (by ext y; simp [and_comm])
    _ ≤ d * (R.card + A.card) := between_le hF bound hG disj
    _ ≤ d * (c' * A.card + A.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right small _)
    _ = _ := by ring

end SimpleGraph.Contacts
