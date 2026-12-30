/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.FourFaces

/-!
# Lemma 3.5. Simplicity of the inserted diagonals

For the proposed diagonal xz across y, the previous corner w is already a
neighbour of x in the part of z. Uniqueness forces the edge xz to be new.
It also determines w and hence the dart xy, since the rotation at x is
injective. Thus even a second copy of the same diagonal is impossible.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {X : Finset V}
  {x y z u : V}

namespace FourFaces

variable (E : FourFaces T f X)

/-- The oriented quadrilateral at y gives a diagonal starting at x. -/
def Start (x y : V) : Prop := y ∈ quads T X ∧ x ∈ E.S.equalPairs f y

theorem start_adj (h : E.Start x y) : T.Adj y x := mem_nbr.mp (mem_filter.mp h.2).1

theorem start_X (h : E.Start x y) : x ∈ X :=
  E.link_in_X (mem_quads.mp h.1).1 (E.start_adj h)

theorem start_opp (h : E.Start x y) : E.Start (E.S.opp y x) y :=
  ⟨h.1, E.opposite h.1 h.2⟩

theorem start_inv (h : E.Start x y) : E.S.opp y (E.S.opp y x) = x :=
  E.S.opp_opp E.at_least_four (E.start_adj h) (mem_quads.mp h.1).2

theorem start_other (h : E.Start x y) : f (E.S.opp y x) ≠ f x := by
  intro e
  have he := (mem_filter.mp h.2).2
  exact E.no_next h.1 h.2 (mem_filter.mpr ⟨mem_nbr.mpr (E.S.first (E.start_adj h)),
    he.symm.trans e.symm⟩)

/-- Previous corner in the link of y, read by moving forward at x. -/
theorem corner (h : E.Start x y) :
    E.S.next x y ∈ other T f X x ∧ f (E.S.next x y) = f (E.S.opp y x) := by
  have he := E.start_adj h
  have hw := E.link_in_X (mem_quads.mp h.1).1 (E.S.second he.symm)
  have heq := (mem_filter.mp (E.start_opp h).2).2
  rw [E.S.four_step E.at_least_four he (mem_quads.mp h.1).2] at heq
  exact ⟨mem_other.mpr ⟨⟨hw, E.S.first he.symm⟩, fun h' => E.start_other h (heq.trans h')⟩,
    heq.symm⟩

theorem absent (h : E.Start x y) : ¬ T.Adj x (E.S.opp y x) := by
  intro he
  obtain ⟨hw, heq⟩ := E.corner h
  have hm := mem_other.mpr ⟨⟨E.start_X (E.start_opp h), he⟩, E.start_other h⟩
  have hv := E.unique (E.start_X h) hw hm heq
  have hd := (mem_quads.mp h.1).2
  have hc := E.S.three_closed (E.start_adj h) hv.symm
  omega

/-- At fixed x the other endpoint identifies the deleted vertex. -/
theorem distinct_diagonals (h : E.Start x y) (h' : E.Start x u)
    (e : E.S.opp y x = E.S.opp u x) : y = u := by
  obtain ⟨hw, heq⟩ := E.corner h
  obtain ⟨hw', heq'⟩ := E.corner h'
  have ha := E.unique (E.start_X h) hw hw' (heq.trans ((congrArg f e).trans heq'.symm))
  exact E.S.next_inj (E.start_adj h).symm (E.start_adj h').symm ha

/-- Simple graph of inserted diagonals, still on the original vertex set. -/
def diagonals : SimpleGraph V where
  Adj a b := ∃ y, E.Start a y ∧ E.S.opp y a = b
  symm := by
    rintro a b ⟨w, hw, rfl⟩
    exact ⟨w, E.start_opp hw, E.start_inv hw⟩
  loopless := by
    constructor
    rintro a ⟨w, hw, ha⟩
    exact E.start_other hw (congrArg f ha)

theorem diagonal_X (h : E.diagonals.Adj x z) : x ∈ X ∧ z ∈ X := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨E.start_X hw, E.start_X (E.start_opp hw)⟩

theorem disjoint_diagonals : Disjoint T E.diagonals := by
  apply SimpleGraph.disjoint_left.mpr
  rintro a b h ⟨w, hw, rfl⟩
  exact E.absent hw h

end FourFaces

end SimpleGraph.Contacts
