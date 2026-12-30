/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.Overview

/-!
# How the contact bound enters the estimate in the introduction

The first-phase rule is stated explicitly. A noncenter passing the
test with threshold six has at least six contacts. The remaining
six-contact guarantee and the estimate for the last phase are the
inputs from the quoted analysis of the distributed algorithm.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace PhaseEstimate

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V}

/-- Test used in the first phase. No set of at most r vertices
other than x dominates all its neighbors. A vertex dominates itself
and its neighbors. -/
def firstChoice (G : SimpleGraph V) (r : ℕ) (x : V) : Prop :=
  ¬ ∃ U : Finset V, U.card ≤ r ∧ x ∉ U ∧
    ∀ y, G.Adj x y → ∃ z ∈ U, y = z ∨ G.Adj y z

/-- All the centers of the parts meeting N[x] suffice to dominate
the neighbors of x. There are exactly k_x + 1 such centers. For
a noncenter, this set avoids x itself. -/
theorem first_contacts {x : V} (hx : x ∉ D)
    (c : V → V) (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v)
    (h2 : ∀ v ∉ D, G.Adj v (c v)) {r : ℕ} (chosen : firstChoice G r x) :
    r ≤ k G (fun v => (⟨c v, hc v⟩ : D)) x := by
  letI : DecidableEq (↥D) := fun _ _ => Classical.propDecidable _
  let a := fun v => (⟨c v, hc v⟩ : D)
  let Z := (insert x (nbr G x)).image a
  let U := Z.image (Subtype.val : D → V)
  have size : U.card = k G a x + 1 := by
    rw [show U = Z.image Subtype.val from rfl, card_image_of_injective _ Subtype.val_injective]
    exact closed_labels G a x
  have miss : x ∉ U := by
    intro h
    obtain ⟨z, _, rfl⟩ := mem_image.mp h
    exact hx z.property
  by_contra! h
  refine chosen ⟨U, ?_, miss, ?_⟩
  · rw [size]
    exact h
  intro y e
  have mem : a y ∈ Z := mem_image_of_mem _ (mem_insert_of_mem (mem_nbr.mpr e))
  refine ⟨c y, mem_image_of_mem _ mem, ?_⟩
  by_cases hy : y ∈ D
  · exact .inl (h1 y hy).symm
  exact .inr (h2 y hy)

/-- The noncenters chosen by the six-vertex rule, together with the
remaining noncenters counted in the first two phases. -/
def counted (G : SimpleGraph V) (D Y : Finset V) :=
  (Dᶜ.filter fun x => firstChoice G 6 x) ∪ Y

/-- Apply the bound for noncenters to the union. For the other
vertices counted in the analysis, the six-contact hypothesis is
the input from the earlier algorithm. -/
theorem first_two (hG : G.IsPlanar) (hn : D.Nonempty)
    (c : V → V) (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v)
    (h2 : ∀ v ∉ D, G.Adj v (c v)) (Y : Finset V)
    (other : ∀ v ∈ Y, v ∉ D ∧ 6 ≤ k G (fun u => (⟨c u, hc u⟩ : D)) v) :
    (counted G D Y).card < D.card := by
  let a := fun u => (⟨c u, hc u⟩ : D)
  have incl : counted G D Y ⊆ Dᶜ.filter fun v => 6 ≤ k G a v := by
    intro x hx
    rcases mem_union.mp hx with first | second
    · obtain ⟨miss, chosen⟩ := mem_filter.mp first
      exact mem_filter.mpr ⟨miss, first_contacts (mem_compl.mp miss) c hc h1 h2 chosen⟩
    exact mem_filter.mpr ⟨mem_compl.mpr (other x second).1, (other x second).2⟩
  apply lt_of_le_of_lt (card_le_card incl)
  by_cases hq : 3 ≤ D.card
  · exact (noncenters hG hq c hc h1 h2).2
  have empty : (Dᶜ.filter fun v => 6 ≤ k G a v) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    have low := (mem_filter.mp hv).2
    have high := k_le_labels G a v
    rw [Fintype.card_coe] at high
    omega
  rw [empty, card_empty]
  exact card_pos.mpr hn

/-- The numerical implication in the introduction. Keep the
last-phase bound explicit, as it comes from the cited LOCAL analysis. -/
theorem factors (hG : G.IsPlanar) (hn : D.Nonempty)
    (c : V → V) (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v)
    (h2 : ∀ v ∉ D, G.Adj v (c v)) (Y : Finset V)
    (other : ∀ v ∈ Y, v ∉ D ∧ 6 ≤ k G (fun u => (⟨c u, hc u⟩ : D)) v)
    (ε last : ℝ) (cost : last ≤ (7 + ε) * D.card) :
    (∀ x, firstChoice G 6 x → firstChoice G 3 x) ∧
    (counted G D Y).card < D.card ∧
    4 * (D.card : ℝ) + last ≤ (11 + ε) * D.card ∧
    ((counted G D Y).card : ℝ) + last < (8 + ε) * D.card := by
  have few := first_two hG hn c hc h1 h2 Y other
  have cast : ((counted G D Y).card : ℝ) < D.card := by exact_mod_cast few
  refine ⟨?_, few, ?_, ?_⟩
  · rintro x h ⟨U, small, miss, cover⟩
    exact h ⟨U, by omega, miss, cover⟩
  · linarith
  · linarith

end PhaseEstimate
end SimpleGraph.Contacts
