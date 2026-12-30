/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Counting
import MdsLean.Contacts.Pieces

/-!
# Edges and contacts inside and across a cut

We count directed incidences, so that no half-integers occur. The sum of
degrees is the sum inside X, twice the cut size, and the sum inside Y.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

/-- Neighbours in the specified set. -/
def withinSet (G : SimpleGraph V) (A : Finset V) (x : V) : Finset V :=
  A.filter (G.Adj x)

/-- Number of darts from A to B. The sets need not be disjoint. -/
def arcs (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (withinSet G B x).card

variable {G H : SimpleGraph V} {A B : Finset V} {x y : V}

@[simp] theorem mem_within : y ∈ withinSet G A x ↔ y ∈ A ∧ G.Adj x y := by
  simp [withinSet]

theorem arcs_symm (G : SimpleGraph V) (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs withinSet
  rw [incidence A B G.Adj]
  refine sum_congr rfl fun y _ => congrArg card ?_
  ext x
  simp [adj_comm]

theorem arcs_mono (h : G ≤ H) (A B : Finset V) : arcs G A B ≤ arcs H A B := by
  refine sum_le_sum fun x _ => card_le_card ?_
  intro y hy
  exact mem_within.mpr ⟨(mem_within.mp hy).1, h (mem_within.mp hy).2⟩

theorem within_induce (G : SimpleGraph V) (A : Finset V) (x : A) :
    (nbr (G.induce (A : Set V)) x).image Subtype.val = withinSet G A x.val := by
  ext y
  rw [mem_image, mem_within]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, (mem_nbr (G := G.induce (A : Set V))).mp hz⟩
  · rintro ⟨hy, he⟩
    exact ⟨⟨y, hy⟩, mem_nbr.mpr he, rfl⟩

theorem arcs_induce (G : SimpleGraph V) (A : Finset V) :
    (∑ x, (nbr (G.induce (A : Set V)) x).card) = arcs G A A := by
  unfold arcs
  rw [← sum_finset_coe _ A]
  refine sum_congr rfl fun x _ => ?_
  rw [← within_induce G A x, card_image_of_injective _ Subtype.val_injective]

section Cut
variable [Fintype V]

theorem within_compl (G : SimpleGraph V) (A : Finset V) (x : V) :
    (withinSet G A x).card + (withinSet G Aᶜ x).card = (nbr G x).card := by
  have e : withinSet G A x = (nbr G x).filter (· ∈ A) := by ext; simp [and_comm]
  have e' : withinSet G Aᶜ x = (nbr G x).filter (· ∉ A) := by ext; simp [and_comm]
  rw [e, e', card_filter_add_card_filter_not]

theorem sum_deg_on (G : SimpleGraph V) (A B : Finset V) :
    arcs G A B + arcs G A Bᶜ = ∑ x ∈ A, (nbr G x).card := by
  unfold arcs
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => within_compl G B x

/-- Handshaking across the cut, with the two induced edge counts doubled. -/
theorem sum_degrees_cut (G : SimpleGraph V) (A : Finset V) :
    (∑ x, (nbr G x).card) = arcs G A A + 2 * arcs G A Aᶜ + arcs G Aᶜ Aᶜ := by
  rw [← sum_add_sum_compl A, ← sum_deg_on G A A, ← sum_deg_on G Aᶜ A,
    arcs_symm G Aᶜ A]
  omega

end Cut

/-- Inside X, the neighbours of x in its own part. -/
def own (G : SimpleGraph V) (f : V → C) (X : Finset V) (x : V) : Finset V :=
  (withinSet G X x).filter fun y => f y = f x

/-- Inside X, the neighbours of x in other parts. -/
def other (G : SimpleGraph V) (f : V → C) (X : Finset V) (x : V) : Finset V :=
  (withinSet G X x).filter fun y => f y ≠ f x

/-- Contacts of x inside X. Their sum over X is the number of contacts in H[X]. -/
def kept (G : SimpleGraph V) (f : V → C) (X : Finset V) (x : V) : ℕ :=
  ((other G f X x).image f).card

variable {f : V → C}

@[simp] theorem mem_own :
    y ∈ own G f A x ↔ (y ∈ A ∧ G.Adj x y) ∧ f y = f x := by simp [own]

@[simp] theorem mem_other :
    y ∈ other G f A x ↔ (y ∈ A ∧ G.Adj x y) ∧ f y ≠ f x := by simp [other]

theorem split_within (G : SimpleGraph V) (f : V → C) (A : Finset V) (x : V) :
    (own G f A x).card + (other G f A x).card = (withinSet G A x).card :=
  card_filter_add_card_filter_not _

section Contacts
variable [Fintype V]

/-- The split into internal and cut contacts at one vertex. Contacts outside X can be charged to cut edges. -/
theorem k_le_kept_cut (G : SimpleGraph V) (f : V → C) (A : Finset V) (x : V) :
    k G f x ≤ kept G f A x + (withinSet G Aᶜ x).card := by
  have hs : foreign G f x ⊆ (other G f A x).image f ∪ (withinSet G Aᶜ x).image f := by
    intro c hc
    obtain ⟨hn, y, he, rfl⟩ := mem_foreign.mp hc
    by_cases h : y ∈ A
    · exact mem_union_left _ (mem_image_of_mem f (mem_other.mpr ⟨⟨h, he⟩, hn⟩))
    · exact mem_union_right _ (mem_image_of_mem f (mem_within.mpr ⟨mem_compl.mpr h, he⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem contacts_kept_cut (G : SimpleGraph V) (f : V → C) (A : Finset V) :
    (∑ x ∈ A, k G f x) ≤ (∑ x ∈ A, kept G f A x) + arcs G A Aᶜ := by
  unfold arcs
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => k_le_kept_cut G f A x

end Contacts

theorem kept_add_own (G : SimpleGraph V) (f : V → C) (A : Finset V) :
    (∑ x ∈ A, kept G f A x) + (∑ x ∈ A, (own G f A x).card) ≤ arcs G A A := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h : kept G f A x ≤ (other G f A x).card := card_image_le
  have := split_within G f A x
  omega

end SimpleGraph.Contacts
