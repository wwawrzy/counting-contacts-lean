/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.PathEnd
import MdsLean.Contacts.FlipMap

/-!
# Moving an endpoint of a cut in a cyclic list of neighbors

The fixed endpoint is b. A step is possible whenever the next vertex w
is different from b and outside the part being split. The same label
may have appeared earlier in the list.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {x y i j : V}

/-- A stage of the cut, with consecutive arcs meeting at exactly two vertices. -/
structure Slide (T : SimpleGraph V) (f : V → C) (x y : V) where
  S : Sphere T
  edge : T.Adj x y
  same : f x = f y
  apart : S.next x y ≠ S.next y x
  clean : ∀ i, T.Adj x i → T.Adj y i → i = S.next x y ∨ i = S.next y x
  outer : ∀ i, T.Adj y i → i ≠ x → f i ≠ f y
  prior : ∀ i, T.Adj x i → i ≠ y → f i = f x → S.next x i = S.next y x

namespace Slide

variable (D : Slide T f x y)

def a := D.S.next x y
def b := D.S.next y x
def w := D.S.next x D.a

theorem xa : T.Adj x D.a := D.S.first D.edge
theorem ya : T.Adj y D.a := D.S.second D.edge
theorem xb : T.Adj x D.b := D.S.second D.edge.symm
theorem yb : T.Adj y D.b := D.S.first D.edge.symm
theorem ab : D.a ≠ D.b := D.apart
theorem xw : T.Adj x D.w := D.S.first D.xa
theorem aw : T.Adj D.a D.w := D.S.second D.xa
theorem before : D.S.next x D.b = y := D.S.face D.edge.symm
theorem after : D.S.next D.a x = y := D.S.back D.edge
theorem fa : f D.a ≠ f x := D.same.symm ▸ D.outer D.a D.ya D.xa.ne.symm
theorem fb : f D.b ≠ f x := D.same.symm ▸ D.outer D.b D.yb D.xb.ne.symm

theorem wy : D.w ≠ y := by
  intro h
  exact D.ab (D.S.next_inj D.xa D.xb (h.trans D.before.symm))

/-- At the next position we still have a neighbor outside our part
and we have yet to return to the fixed endpoint. -/
def Room : Prop := D.w ≠ D.b ∧ f D.w ≠ f x

variable (h : D.Room)
include h

theorem fresh : ¬ T.Adj D.w y := by
  intro he
  exact (D.clean _ D.xw he.symm).elim D.aw.ne.symm h.1

/-- Exchange x-a for y-w. -/
def flip (h : D.Room) : Flip T x D.a :=
  ⟨D.S, D.xa, by rw [D.after]; exact D.wy, by rw [D.after]; exact D.fresh h⟩

theorem flip_a : (D.flip h).a = D.w := rfl
theorem flip_b : (D.flip h).b = y := D.after

theorem adj : (D.flip h).graph.Adj i j ↔
    (T.Adj i j ∧ ¬ Flip.cut x D.a i j) ∨ Flip.cut D.w y i j := by
  change _ ∨ Flip.cut (D.flip h).a (D.flip h).b i j ↔ _
  rw [D.flip_b h, D.flip_a h]

theorem left : (D.flip h).graph.Adj x i ↔ T.Adj x i ∧ i ≠ D.a := by
  rw [D.adj h]
  simp [Flip.cut, D.xa.ne, D.xw.ne, D.edge.ne]

theorem right : (D.flip h).graph.Adj y i ↔ T.Adj y i ∨ i = D.w := by
  rw [D.adj h]
  simp [Flip.cut, D.ya.ne, D.edge.ne.symm, D.wy.symm]

theorem left_step : (D.flip h).sphere.next x y = D.w := by
  have hh := (D.flip h).step_xb
  rw [D.flip_b h] at hh
  exact hh

theorem right_step : (D.flip h).sphere.next y x = D.b :=
  (D.flip h).unchanged D.edge.symm rfl
    (by simp [Flip.cut, D.xa.ne, D.ab.symm])
    (by simp [Flip.cut, D.ab.symm, D.xb.ne.symm])

theorem other_side : (D.flip h).sphere.next D.b x = D.S.next D.b x := by
  have ne : D.S.next D.b x ≠ D.a := by
    intro e
    have hh := D.S.face D.xb.symm
    rw [e] at hh
    exact h.1 hh
  exact (D.flip h).unchanged D.xb.symm rfl
    (by simp [Flip.cut, ne, D.xa.ne])
    (by simp [Flip.cut, D.ab.symm, D.xb.ne.symm])

/-- Advance by one position, keeping b and the triangle on the other side of xb. -/
def advance (h : D.Room) : Slide (D.flip h).graph f x y where
  S := (D.flip h).sphere
  edge := (D.left h).mpr ⟨D.edge,D.ya.ne⟩
  same := D.same
  apart := by rw [D.left_step h, D.right_step h]; exact h.1
  clean := by
    intro i hi hj
    obtain ⟨he,hne⟩ := (D.left h).mp hi
    rw [D.left_step h, D.right_step h]
    rcases (D.right h).mp hj with hh | hh
    · exact .inr ((D.clean _ he hh).resolve_left hne)
    · exact .inl hh
  outer := by
    intro i hi hn
    rcases (D.right h).mp hi with he | rfl
    · exact D.outer _ he hn
    · exact fun he => h.2 (he.trans D.same.symm)
  prior := by
    intro i hi hn he
    have ht := ((D.left h).mp hi).1
    rw [D.right_step h]
    exact (D.flip h).unchanged ht (D.prior _ ht hn he)
      (by simp [Flip.cut, D.ab.symm, D.xb.ne.symm])
      (by simp [Flip.cut, D.ab.symm, D.xb.ne.symm])

end Slide

end SimpleGraph.Contacts
