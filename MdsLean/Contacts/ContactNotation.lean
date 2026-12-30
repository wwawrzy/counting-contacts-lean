/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Basic

/-!
# Definition 1.1. A contact, its count at a vertex and its sum over a set

The label of each vertex specifies its part. A part meets the open
neighborhood and contributes one contact exactly when the vertex
itself is outside that part.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {V C : Type} [Fintype V] (G : SimpleGraph V) (f : V → C)

/-- The notation k_G(X) in the manuscript. -/
abbrev kSet (X : Finset V) : ℕ := ∑ x ∈ X, k G f x

omit [Fintype V] in
/-- All labels occur and give connected induced subgraphs. -/
theorem connected_parts :
    Parts G f ↔ ∀ c, (G.induce {x | f x = c}).Connected := by
  constructor
  · intro P c
    obtain ⟨x, hx⟩ := P.onto c
    exact { preconnected := P.conn c, nonempty := ⟨⟨x, hx⟩⟩ }
  intro parts
  refine ⟨?_, fun c => (parts c).preconnected⟩
  intro c
  obtain ⟨x⟩ := (parts c).nonempty
  exact ⟨x.val, x.property⟩

/-- Several neighbors of x in one part still give only one contact. -/
theorem count_contacts [Fintype C] (x : V) :
    k G f x = (univ.filter fun c => f x ≠ c ∧ ∃ y, G.Adj x y ∧ f y = c).card := by
  apply congrArg Finset.card
  ext c
  rw [mem_foreign, mem_filter, and_iff_right (mem_univ _)]
  exact and_congr_left' ne_comm

end SimpleGraph.Contacts
