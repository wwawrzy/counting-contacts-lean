/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Links

/-!
# The cyclic order of a quadrilateral

At a deleted vertex y the four corners are x, its successor, the opposite
corner, and its predecessor. The choice of diagonal is in FourFaces.lean.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type*}

variable [Fintype V] {T : SimpleGraph V} {X : Finset V} {x y z : V}

namespace Sphere

variable (S : Sphere T)

/-- Two steps in a link. -/
def opp (y x : V) : V := S.next y (S.next y x)

theorem adj_opp (he : T.Adj y x) : T.Adj y (S.opp y x) := S.first (S.first he)

/-- A 3-cycle in a link exhausts the link. -/
theorem three_closed (he : T.Adj y x) (h : S.opp y x = S.next x y) :
    (nbr T y).card ≤ 3 := by
  let A : Finset V := {x, S.next y x, S.next x y}
  have sub : nbr T y ⊆ A := by
    intro w hw
    refine S.around y (· ∈ A) he (mem_nbr.mp hw) (by simp [A]) ?_
    intro z _ hz
    simp only [A, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr h)
    · exact .inl (S.face he.symm)
  have hc := card_le_card sub
  have ha := card_insert_le x ({S.next y x, S.next x y} : Finset V)
  have hb := card_insert_le (S.next y x) ({S.next x y} : Finset V)
  rw [card_singleton] at hb
  unfold A at hc
  omega

theorem four_list (hn : 4 ≤ Fintype.card V) (he : T.Adj y x)
    (hd : (nbr T y).card = 4) :
    nbr T y = {S.opp y x, x, S.next y x, S.next x y} := by
  obtain ⟨sub, hc⟩ := S.three_neighbours hn he
  have ne : S.opp y x ∉ ({x, S.next y x, S.next x y} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨S.next_next_ne hn he, (S.second (S.first he)).ne.symm, fun h => by
      have := S.three_closed he h
      omega⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset (mem_nbr.mpr (S.adj_opp he)) sub)
  rw [card_insert_of_notMem ne, hc, hd]

theorem four_step (hn : 4 ≤ Fintype.card V) (he : T.Adj y x)
    (hd : (nbr T y).card = 4) : S.next y (S.opp y x) = S.next x y := by
  have ha := S.adj_opp he
  have hm := mem_nbr.mpr (S.first ha)
  rw [S.four_list hn he hd] at hm
  simp only [mem_insert, mem_singleton] at hm
  have ne : S.next y (S.opp y x) ≠ x := by
    intro h
    have e := S.next_inj ha (S.second he.symm) (h.trans (S.face he.symm).symm)
    have := S.three_closed he e
    omega
  exact ((hm.resolve_left (S.second ha).ne.symm).resolve_left ne).resolve_left
    (S.next_next_ne hn (S.first he))

theorem opp_opp (hn : 4 ≤ Fintype.card V) (he : T.Adj y x)
    (hd : (nbr T y).card = 4) : S.opp y (S.opp y x) = x := by
  rw [opp, S.four_step hn he hd, S.face he.symm]

end Sphere

/-- Deleted vertices of degree four. -/
def quads (T : SimpleGraph V) (X : Finset V) : Finset V :=
  Xᶜ.filter fun y => (nbr T y).card = 4

@[simp] theorem mem_quads : y ∈ quads T X ↔ y ∉ X ∧ (nbr T y).card = 4 := by
  simp [quads]

end SimpleGraph.Contacts
