/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Restricted

/-!
# Edges required to connect the parts

Count each child edge of the rooted forest at both endpoints. Equality forces
all same-part edges to lie in the forest. In every nonempty subset a vertex
of greatest height then has at most one neighbour of its own colour.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {G : SimpleGraph V} {f : V → C} {R X : Finset V}

/-- Count directed incidences of edges inside the parts. -/
def internal (G : SimpleGraph V) (f : V → C) : ℕ :=
  ∑ x, (own G f univ x).card

/-- All same-part edges lie in X. -/
theorem Separate.internal_eq (s : Separate f X) (G : SimpleGraph V) :
    internal G f = ∑ x ∈ X, (own G f X x).card := by
  have he (x : V) : own G f univ x = own G f X x := by
    ext y
    simp only [mem_own, mem_univ, true_and]
    constructor
    · rintro ⟨ha, he⟩
      have hy : y ∈ X := by
        by_contra hn
        exact ha.ne (s _ hn _ he).symm
      exact ⟨⟨hy, ha⟩, he⟩
    · exact fun h => ⟨h.1.2, h.2⟩
  unfold internal
  simp_rw [he]
  refine (sum_subset (subset_univ X) ?_).symm
  intro x _ hx
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨⟨_, ha⟩, he'⟩ := mem_own.mp hy
  exact ha.ne (s x hx y he'.symm)

/-- All children of x. -/
def Forest.kids (F : Forest G f R) (x : V) : Finset V :=
  (univ \ R).filter fun y => F.up y = x

/-- The forest neighbours of x. -/
def Forest.near (F : Forest G f R) (x : V) : Finset V :=
  if x ∈ R then F.kids x else insert (F.up x) (F.kids x)

theorem Forest.mem_near (F : Forest G f R) (x y : V) :
    y ∈ F.near x ↔ (y ∉ R ∧ F.up y = x) ∨ (x ∉ R ∧ F.up x = y) := by
  by_cases h : x ∈ R
  · simp [Forest.near, Forest.kids, h]
  · simp [Forest.near, Forest.kids, h, or_comm, eq_comm]

theorem Forest.near_sub (F : Forest G f R) (x : V) :
    F.near x ⊆ own G f univ x := by
  intro y hy
  apply mem_own.mpr
  rcases (F.mem_near x y).mp hy with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨⟨mem_univ _, (F.step y h).1.symm⟩, (F.same y).symm⟩
  · exact ⟨⟨mem_univ _, (F.step x h).1⟩, F.same x⟩

theorem Forest.sum_near (F : Forest G f R) :
    (∑ x, (F.near x).card) = 2 * (univ \ R).card := by
  have e (x : V) : (F.near x).card = (F.kids x).card + if x ∈ univ \ R then 1 else 0 := by
    by_cases h : x ∈ R
    · simp [Forest.near, h]
    have hn : F.up x ∉ F.kids x := by
      intro hu
      obtain ⟨hp, he⟩ := mem_filter.mp hu
      have hl := (F.step _ (mem_sdiff.mp hp).2).2
      rw [he] at hl
      exact hl.not_ge (F.step x h).2.le
    simp [Forest.near, h, card_insert_of_notMem hn]
  simp_rw [e, Forest.kids]
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter (univ \ R) univ F.up, sum_boole]
  simp [two_mul]
  congr 1
  ext
  simp

/-- Every part needs a spanning tree, hence there are at least n − q edges. -/
theorem internal_lower [Fintype C] (P : Parts G f) :
    2 * Fintype.card V ≤ internal G f + 2 * Fintype.card C := by
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  have h : (∑ x, (F.near x).card) ≤ internal G f :=
    sum_le_sum fun x _ => card_le_card (F.near_sub x)
  rw [F.sum_near] at h
  have hh := card_sdiff_add_card_eq_card (subset_univ R)
  rw [hr, card_univ] at hh
  omega

/-- Acyclicity criterion used for cotrees. -/
def Thin (G : SimpleGraph V) (f : V → C) : Prop :=
  ∀ A : Finset V, A.Nonempty → ∃ x ∈ A, (own G f A x).card ≤ 1

/-- In the equality case the spanning trees exhaust the same-part edges. -/
theorem thin_of_internal_eq [Fintype C] (P : Parts G f)
    (h : internal G f + 2 * Fintype.card C = 2 * Fintype.card V) :
    Thin G f := by
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  have e : (∑ x, (F.near x).card) = ∑ x, (own G f univ x).card := by
    rw [F.sum_near]
    have hh := card_sdiff_add_card_eq_card (subset_univ R)
    rw [hr, card_univ] at hh
    unfold internal at h
    omega
  have eq (x : V) : F.near x = own G f univ x := by
    have hc := (sum_eq_sum_iff_of_le (fun z _ => card_le_card (F.near_sub z))).mp e x (mem_univ x)
    exact eq_of_subset_of_card_le (F.near_sub x) hc.ge
  intro A hA
  obtain ⟨x, hx, ht⟩ := exists_max_image A F.ht hA
  refine ⟨x, hx, ?_⟩
  have parent (y) (hy : y ∈ own G f A x) : F.up x = y := by
    obtain ⟨⟨hyA, he⟩, heq⟩ := mem_own.mp hy
    have hh : y ∈ F.near x := (eq x).symm ▸ mem_own.mpr ⟨⟨mem_univ _, he⟩, heq⟩
    rcases (F.mem_near x y).mp hh with ⟨hn, hu⟩ | ⟨_, hu⟩
    · have hlt := (F.step y hn).2
      rw [hu] at hlt
      exact (hlt.not_ge (ht _ hyA)).elim
    · exact hu
  exact card_le_one.mpr fun y hy z hz => (parent _ hy).symm.trans (parent _ hz)

end SimpleGraph.Contacts
