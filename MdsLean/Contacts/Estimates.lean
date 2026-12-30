/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Internal
import MdsLean.Contacts.Eleven

/-!
# Completion to a plane triangulation

Completing a graph preserves a connected partition. The degree sum
of the completed graph gives the edge bound for its subgraphs.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {G T : SimpleGraph V} {f : V → C}

/-- Triangulation on exactly the given vertex set, containing all graph edges. -/
def Fill (G : SimpleGraph V) : Prop :=
  ∃ T : SimpleGraph V, G ≤ T ∧ Nonempty (Sphere T)

theorem Fill.mono (h : Fill T) (hg : G ≤ T) : Fill G := by
  obtain ⟨U, hu, hs⟩ := h
  exact ⟨U, hg.trans hu, hs⟩

theorem Fill.completion (h : Fill G) (hn : 4 ≤ Fintype.card V) :
    ∃ T, Completion G T := by
  obtain ⟨T, ht, ⟨S⟩⟩ := h
  exact ⟨T, S.completion ht hn⟩

theorem Fill.size (h : Fill G) :
    (∑ x, (nbr G x).card) + 12 ≤ 6 * Fintype.card V := by
  obtain ⟨T, ht, ⟨S⟩⟩ := h
  refine le_trans (Nat.add_le_add_right ?_ 12) S.size.le
  refine sum_le_sum fun x _ => card_le_card ?_
  exact fun _ hy => mem_nbr.mpr (ht (mem_nbr.mp hy))

omit [Fintype V] in
theorem Parts.more (P : Parts G f) (h : G ≤ T) : Parts T f := by
  refine ⟨P.onto, fun c => (P.conn c).mono ?_⟩
  exact fun _ _ he => h he

end SimpleGraph.Contacts
