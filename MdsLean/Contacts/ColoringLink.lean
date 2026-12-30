/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Overview
import MdsLean.SimpleGraph.Treewidth.Defs

/-!
# The two list coloring formulations for Theorem 1.5

The proof of the criterion itself is in DvorakNorin.lean. This module
identifies the formulation with the least admissible integer and the
equivalent condition about all lists with at least t colors.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


/-- There is a uniform bound on treewidth throughout the class. -/
def BoundedWidth (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∃ w : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), F V G → G.treeWidth ≤ w

/-- Lists of at least t distinct colors admit a coloring with uniformly
bounded connected monochromatic subgraphs. It is enough to check induced
subgraphs on the same vertex sets, since adding edges preserves connectivity. -/
def ClusteredLists (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (t : ℕ) : Prop :=
  ∃ bound : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), F V G →
    ∀ (Color : Type) (lists : V → Finset Color), (∀ v, t ≤ (lists v).card) →
      ∃ paint : V → Color, (∀ v, paint v ∈ lists v) ∧
        ∀ X : Finset V, (G.induce (X : Set V)).Connected →
          (∀ v ∈ X, ∀ w ∈ X, paint v = paint w) → X.card ≤ bound

/-- The clustered list chromatic number exists and is at most t.
The formulation also handles a class with no admissible number. -/
def ListNumberAtMost (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (t : ℕ) : Prop :=
  ∃ u ≤ t, IsLeast {r | ClusteredLists F r} u

/-- Lists with at least t colors are also lists with at least u colors
when u ≤ t. Thus the least admissible number is at most t exactly
when t itself is admissible. -/
theorem list_number_iff (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (t : ℕ) :
    ListNumberAtMost F t ↔ ClusteredLists F t := by
  constructor
  · rintro ⟨u, le, admissible, _⟩
    obtain ⟨b, color⟩ := (show ClusteredLists F u from admissible)
    exact ⟨b, fun V _ G hG C lists big => color V G hG C lists fun v => le.trans (big v)⟩
  intro valid
  have some : ∃ r, ClusteredLists F r := ⟨t, valid⟩
  exact ⟨Nat.find some, Nat.find_min' some valid, Nat.find_spec some, fun _ h => Nat.find_min' some h⟩

end SimpleGraph.Contacts
