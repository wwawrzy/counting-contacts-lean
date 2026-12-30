/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Degrees

/-!
# Theorem 1.2. Insertion into an existing part

The new vertex takes the label of the third corner. The triangle on
the same base still has three different labels. Every old contact is
retained and the new vertex sees the other two labels.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {T : SimpleGraph V} {f : V → C} {A : Finset V} {x : V}

/-- Give a new vertex the label of x. -/
def repeatAt (f : V → C) (x : V) (w : Option V) := f (w.getD x)

theorem Parts.repeatAt (P : Parts T f) (hx : x ∈ A) :
    Parts (fan T A) (Contacts.repeatAt f x) := by
  apply parts_of_propagate
  · intro c
    obtain ⟨i, hi⟩ := P.onto c
    exact ⟨some i, hi⟩
  intro p i j e hp hs
  have start : p (some (i.getD x)) := by
    cases i with
    | none => exact hs none (some x) rfl hx hp
    | some u => exact hp
  have hh : p (some (j.getD x)) :=
    P.propagate (p := fun v => p (some v)) (show f (i.getD x) = f (j.getD x) from e)
      start (fun u v he ha => hs (some u) (some v) he ha)
  cases j with
  | none => exact hs (some x) none rfl hx hh
  | some v => exact hh

variable [Fintype V]

namespace Tile

variable (B : Tile T)

def rainbow (f : V → C) : Prop :=
  f B.x ≠ f B.y ∧ f B.x ≠ f B.z ∧ f B.y ≠ f B.z

/-- Keeping the same base gives another suitable face. -/
def child : Tile (fan T B.corners) := ⟨B.insertSphere, some B.x, some B.y, B.edge⟩

theorem child_rainbow (h : B.rainbow f) : B.child.rainbow (repeatAt f B.z) := by
  have hh : B.child.z = none := B.insert_third
  rw [rainbow, hh]
  exact h

theorem two_contacts (h : B.rainbow f) :
    2 ≤ k (fan T B.corners) (repeatAt f B.z) none := by
  have hs : ({f B.x, f B.y} : Finset C) ⊆
      foreign (fan T B.corners) (repeatAt f B.z) none :=
    insert_subset (mem_foreign.mpr ⟨h.2.1, some B.x, B.cx, rfl⟩)
      (singleton_subset_iff.mpr (mem_foreign.mpr ⟨h.2.2, some B.y, B.cy, rfl⟩))
  exact (card_pair h.1).ge.trans (card_le_card hs)

end Tile

end SimpleGraph.Contacts
