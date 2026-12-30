/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Unused

/-!
# The degree example used in Theorem 1.2

Start with the vertices of X. Stack in distinct original faces as long
as possible, then keep using a face incident with an edge of X. Retaining
the third edge at a late insertion cannot decrease the sum on X.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {X : Finset V} {a q : ℕ}

theorem Sphere.choose_face (S : Sphere T)
    (edge : ∃ i ∈ X, ∃ j ∈ X, T.Adj i j)
    (hc : 6 * X.card ≤ (S.inside X).card + 12 + 3 * (Fintype.card V - X.card)) :
    ∃ A : Tile T, A.S = S ∧ 2 ≤ (X ∩ A.corners).card ∧
      (Fintype.card V + 4 < 3 * X.card → 3 ≤ (X ∩ A.corners).card) := by
  by_cases hn : Fintype.card V + 4 < 3 * X.card
  · have := card_le_univ X
    obtain ⟨A, hA, hs⟩ := S.available (X := X) (by omega)
    exact ⟨A, hA, by rw [A.three_left hs]; decide, fun _ => (A.three_left hs).ge⟩
  · obtain ⟨i, hi, j, hj, he⟩ := edge
    let A : Tile T := ⟨S, i, j, he⟩
    exact ⟨A, rfl, A.two_left hi hj, fun h => (hn h).elim⟩

/-- Auxiliary invariant. The available darts suffice until q = 3a − 4. -/
theorem degree_run (ha : 3 ≤ a) (hq : a ≤ q) :
    ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W) (S : Sphere U) (X : Finset W),
      Fintype.card W = q ∧ X.card = a ∧ (∃ i ∈ X, ∃ j ∈ X, U.Adj i j) ∧
      6 * a ≤ (S.inside X).card + 12 + 3 * (q - a) ∧
      min (3 * a + 3 * q - 12) (6 * a + 2 * q - 16) ≤ ∑ i ∈ X, (nbr U i).card := by
  induction q, hq using Nat.le_induction with
  | base =>
    obtain ⟨W, _, U, A, hc, _, _⟩ := stacked ha
    refine ⟨W, inferInstance, U, A.S, univ, hc, card_univ.trans hc,
      ⟨_, mem_univ _, _, mem_univ _, A.edge⟩, ?_, ?_⟩
    · have := A.S.initial
      omega
    · have := A.S.size
      omega
  | succ q hq ih =>
    obtain ⟨W, _, U, S, X, hc, hx, he, hl, hs⟩ := ih
    obtain ⟨A, rfl, h2, h3⟩ := S.choose_face he (by rwa [hx, hc])
    refine ⟨Option W, inferInstance, _, A.insertSphere, X.image some,
      (Fintype.card_option.trans (congrArg (· + 1) hc)),
      (card_image_of_injective _ (Option.some_injective W)).trans hx, ?_, ?_, ?_⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := he
      exact ⟨_, mem_image_of_mem some hi, _, mem_image_of_mem some hj, fan_some.mpr hij⟩
    · have := A.inside_left X
      omega
    · rw [fan_sum]
      omega

end SimpleGraph.Contacts
