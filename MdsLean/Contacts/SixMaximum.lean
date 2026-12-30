/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ThreeSix
import MdsLean.Contacts.Examples

/-!
# The degree examples for six contacts

For every even order at least eight take a (3,6) triangulation. Increase
an even order by one using a single insertion. At order seven use two
universal vertices. These examples use singleton parts throughout.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {q : ℕ}

theorem six_even_example (hq : 8 ≤ q) (he : Even q) : SingleHigh 6 q (six q) := by
  have hh := six_even (by omega) he
  have hs : Even (six q) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 2, by omega⟩
  obtain ⟨W, _, U, ⟨S⟩, h⟩ := threeSix_sufficient hs (by omega)
  have hc := h.size.trans hh
  obtain ⟨X, hx, _, h6, _⟩ := h
  refine ⟨W, inferInstance, U, S.plane, hc, hx.ge.trans (heavy_card_of_subset ?_)⟩
  intro i hi
  rw [k_id, h6 i hi]

theorem six_seven_example : SingleHigh 6 7 2 := by
  obtain ⟨W, _, G, A, hc, hx, hy⟩ := stacked (by decide : 3 ≤ 7)
  refine ⟨W, inferInstance, G, A.S.plane, hc, (card_pair A.edge.ne).ge.trans
    (heavy_card_of_subset ?_)⟩
  intro i hi
  rw [k_id]
  rcases mem_insert.mp hi with rfl | hi
  · omega
  · rw [mem_singleton.mp hi]
    omega

theorem six_singleton (q : ℕ) : SingleHigh 6 q (six q) := by
  by_cases h : q ≤ 6
  · rw [six, if_pos h]
    exact zero_example _ _
  by_cases h7 : q = 7
  · subst q; exact six_seven_example
  by_cases he : Even q
  · exact six_even_example (by omega) he
  have hn := six_odd (by omega) he
  have ne : q ≠ q / 2 + q / 2 := fun h => he ⟨_, h⟩
  have hp : Even (q - 1) := ⟨q / 2, by omega⟩
  have h8 : 8 ≤ q - 1 := by omega
  have hh := six_even (by omega) hp
  have h' := (six_even_example h8 hp).next (by omega)
  rwa [show q - 1 + 1 = q by omega, show six (q - 1) = six q by omega] at h'

end SimpleGraph.Contacts
