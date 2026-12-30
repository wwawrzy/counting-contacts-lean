/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Inversion
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-!
# Six directions on a triangular lattice

Opposite steps are negatives and indices are in cyclic order modulo six.
The parity conditions ensure that no edge is collapsed by inversion and
the only repeated neighbours occur at fixed points.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {A : Type*} [AddCommGroup A]

/-- Algebraic data for a finite triangular grid before taking the quotient. -/
structure Directions (A : Type*) [AddCommGroup A] where
  d : Fin 6 → A
  opposite : ∀ i, d (i + 3) = -d i
  triangle : ∀ i, d i + d (i + 2) = d (i + 1)
  distinct : Function.Injective d
  odd : ∀ i v, d i ≠ v + v
  parity : ∀ i j v, d i + d j = v + v → i = j ∨ i = j + 3
  generate : ∀ P : A → Prop, P 0 → (∀ v i, P v → P (v + d i)) → ∀ v, P v

namespace Directions

variable (D : Directions A) (F : Fold A V) {v w : A} {i j : Fin 6}

theorem nonzero (i : Fin 6) : D.d i ≠ 0 := by
  simpa only [add_zero] using D.odd i 0

theorem reverse (v : A) (i : Fin 6) : v + D.d i + D.d (i + 3) = v := by
  rw [D.opposite, add_neg_cancel_right]

theorem triangle_step (v : A) (i : Fin 6) : v + D.d i + D.d (i + 2) = v + D.d (i + 1) := by
  rw [add_assoc, D.triangle]

theorem third_step (v : A) (i : Fin 6) : v + D.d i + D.d (i + 2 + 1) = v := by
  rw [show i + 2 + 1 = i + 3 by rw [add_assoc]; rfl, D.reverse]

theorem no_loop (v : A) (i : Fin 6) : F.p v ≠ F.p (v + D.d i) := by
  intro e
  rcases (F.same _ _).mp e with h | h
  · exact D.nonzero i (add_left_cancel (a := v) (h.symm.trans (add_zero _).symm))
  · have hh := congrArg Neg.neg h
    rw [neg_neg] at hh
    apply D.odd i (-v)
    calc
      D.d i = -v + (v + D.d i) := (neg_add_cancel_left v _).symm
      _ = -v + -v := congrArg (-v + ·) hh.symm

def atDir (v : A) (i : Fin 6) := F.p (v + D.d i)

theorem at_neg (v : A) (i : Fin 6) : D.atDir F (-v) (i + 3) = D.atDir F v i := by
  unfold atDir
  rw [D.opposite, ← neg_add, F.neg]

theorem at_fixed (h : v = -v) (i : Fin 6) :
    D.atDir F v (i + 3) = D.atDir F v i :=
  (congrArg (fun w => D.atDir F w (i + 3)) h).trans (D.at_neg F v i)

theorem collision (e : D.atDir F v i = D.atDir F v j) :
    i = j ∨ (i = j + 3 ∧ v = -v) := by
  rcases (F.same _ _).mp e with he | he
  · exact .inl (D.distinct (add_left_cancel he))
  rw [neg_add] at he
  have hh : D.d i + D.d j = -v + -v := by
    calc
      D.d i + D.d j = -v + ((v + D.d i) + D.d j) := by
        rw [← add_assoc (-v), neg_add_cancel_left]
      _ = -v + -v := by rw [he, neg_add_cancel_right]
  rcases D.parity i j _ hh with h | h
  · exact .inl h
  · rw [h, D.opposite] at he
    exact .inr ⟨h, add_right_cancel he⟩

theorem next_unique (e : D.atDir F v i = D.atDir F v j) :
    D.atDir F v (i + 1) = D.atDir F v (j + 1) := by
  rcases D.collision F e with rfl | ⟨rfl, h⟩
  · rfl
  · rw [add_right_comm, D.at_fixed F h]

theorem lift_edge (e : F.p v = F.p w) (i : Fin 6) :
    ∃ j, D.atDir F w j = D.atDir F v i ∧
      D.atDir F w (j + 1) = D.atDir F v (i + 1) := by
  rcases (F.same _ _).mp e with rfl | h
  · exact ⟨i, rfl, rfl⟩
  have h' : w = -v := by rw [h, neg_neg]
  subst w
  exact ⟨i + 3, D.at_neg F _ _, by rw [add_right_comm, D.at_neg]⟩

end Directions

end SimpleGraph.Contacts
