/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Examples
import MdsLean.Contacts.Planarity

/-!
# The numbers whose maxima we study

The maxima in Theorems 1.2 and 1.3 are the greatest elements of the sets in this file. Every set
ranges over all planar graphs, so the types V and C of vertices and parts are not fixed.
-/

open Finset
noncomputable section

namespace SimpleGraph.Contacts

/-- The total numbers of contacts of a vertices, over all planar graphs and all their connected
partitions into q parts. -/
def contactSums (a q : ℕ) : Set ℕ :=
  {s | ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (G : SimpleGraph V) (f : V → C)
      (X : Finset V), G.IsPlanar ∧ Parts G f ∧ Fintype.card C = q ∧ X.card = a ∧
        ∑ x ∈ X, k G f x = s}

/-- The sums of a degrees in planar graphs on q vertices. -/
def degreeSums (a q : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (X : Finset V),
    G.IsPlanar ∧ Fintype.card V = q ∧ X.card = a ∧ ∑ x ∈ X, (nbr G x).card = s}

/-- The numbers of vertices with at least r contacts, over all planar graphs and all their
connected partitions into q parts. -/
def contactCounts (r q : ℕ) : Set ℕ :=
  {b | ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (G : SimpleGraph V) (f : V → C),
    G.IsPlanar ∧ Parts G f ∧ Fintype.card C = q ∧ (univ.filter fun x => r ≤ k G f x).card = b}

/-- The same numbers for the partitions in which every part induces a path. -/
def pathCounts (r q : ℕ) : Set ℕ :=
  {b | ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (G : SimpleGraph V) (f : V → C),
    G.IsPlanar ∧ Parts G f ∧ Paths G f ∧ Fintype.card C = q ∧
      (univ.filter fun x => r ≤ k G f x).card = b}

/-- The numbers of vertices of degree at least r in planar graphs on q vertices. -/
def degreeCounts (r q : ℕ) : Set ℕ :=
  {b | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.IsPlanar ∧ Fintype.card V = q ∧
    (univ.filter fun x => r ≤ (nbr G x).card).card = b}

variable {a q r b : ℕ}

/-! If the parts are single vertices, then contacts are degrees. -/

theorem degreeSums_sub (a q : ℕ) : degreeSums a q ⊆ contactSums a q := by
  rintro s ⟨V, _, G, X, h1, h2, h3, h4⟩
  exact ⟨V, V, inferInstance, inferInstance, G, id, X, h1, singleton_parts G, h2, h3,
    by simpa only [k_id] using h4⟩

theorem degreeCounts_sub (r q : ℕ) : degreeCounts r q ⊆ contactCounts r q := by
  rintro b ⟨V, _, G, h1, h2, h3⟩
  exact ⟨V, V, inferInstance, inferInstance, G, id, h1, singleton_parts G, h2,
    by simpa only [k_id] using h3⟩

theorem pathCounts_sub (r q : ℕ) : pathCounts r q ⊆ contactCounts r q := by
  rintro b ⟨V, C, _, _, G, f, h1, h2, _, h4, h5⟩
  exact ⟨V, C, inferInstance, inferInstance, G, f, h1, h2, h4, h5⟩

/-- An example with single vertices as parts that reaches the maximum. -/
theorem mem_degreeCounts (h : SingleHigh r q b) (hb : ∀ b' ∈ contactCounts r q, b' ≤ b) :
    b ∈ degreeCounts r q := by
  obtain ⟨V, _, G, h1, h2, h3⟩ := h
  have h4 : (univ.filter fun x => r ≤ (nbr G x).card).card ∈ degreeCounts r q :=
    ⟨V, inferInstance, G, plane_iff_isPlanar.mp h1, h2, rfl⟩
  have h5 := hb _ (degreeCounts_sub r q h4)
  simp only [heavy, k_id] at h3
  exact le_antisymm h5 h3 ▸ h4

end SimpleGraph.Contacts
