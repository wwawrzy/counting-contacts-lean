/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Directions

/-!
# Rotation on the quotient triangular grid

A neighbour is the image of one of six unit steps from any representative.
Turning by one direction commutes with inversion. The triangle equation
closes the faces, and the six cyclic steps visit every neighbour.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Directions

variable {A : Type*} [AddCommGroup A] (D : Directions A) (F : Fold A V) {x y : V}

def graph : SimpleGraph V where
  Adj x y := ∃ v i, F.p v = x ∧ D.atDir F v i = y
  symm := by
    rintro x y ⟨v,i,rfl,rfl⟩
    exact ⟨v + D.d i, i + 3, rfl, congrArg F.p (D.reverse v i)⟩
  loopless := by
    constructor
    rintro x ⟨v,i,rfl,e⟩
    exact D.no_loop F v i e.symm

theorem edge (v : A) (i : Fin 6) : (D.graph F).Adj (F.p v) (D.atDir F v i) :=
  ⟨v,i,rfl,rfl⟩

theorem neighbours (v : A) :
    (D.graph F).Adj (F.p v) y ↔ ∃ i, D.atDir F v i = y := by
  constructor
  · rintro ⟨w,i,h,rfl⟩
    obtain ⟨j,hj,_⟩ := D.lift_edge F h i
    exact ⟨j,hj⟩
  · rintro ⟨i,rfl⟩
    exact D.edge F v i

theorem connected : (D.graph F).Preconnected := by
  have grow (v : A) : (D.graph F).Reachable (F.p 0) (F.p v) :=
    D.generate (fun w => (D.graph F).Reachable (F.p 0) (F.p w)) Reachable.rfl
      (fun w i hr => hr.trans (D.edge F w i).reachable) v
  intro x y
  obtain ⟨v,rfl⟩ := F.onto x
  obtain ⟨w,rfl⟩ := F.onto y
  exact (grow v).symm.trans (grow w)

theorem has_step (x y : V) :
    ∃ z, ∀ v i, F.p v = x → D.atDir F v i = y → D.atDir F v (i + 1) = z := by
  by_cases he : (D.graph F).Adj x y
  · obtain ⟨v,i,rfl,rfl⟩ := he
    refine ⟨D.atDir F v (i+1), ?_⟩
    intro w j h e
    obtain ⟨k, hk, hh⟩ := D.lift_edge F h j
    exact hh.symm.trans (D.next_unique F (hk.trans e))
  · exact ⟨x, fun v i h e => (he ⟨v,i,h,e⟩).elim⟩

def step (x y : V) : V := (D.has_step F x y).choose

theorem turn (v : A) (i : Fin 6) :
    D.step F (F.p v) (D.atDir F v i) = D.atDir F v (i + 1) :=
  ((D.has_step F _ _).choose_spec v i rfl rfl).symm

theorem face_rule (h : (D.graph F).Adj x y) :
    (D.graph F).Adj y (D.step F x y) ∧ D.step F y (D.step F x y) = x := by
  obtain ⟨v,i,rfl,rfl⟩ := h
  have hh : D.atDir F v (i + 1) = D.atDir F (v + D.d i) (i + 2) :=
    congrArg F.p (D.triangle_step v i).symm
  rw [D.turn, hh]
  refine ⟨D.edge F _ _, ?_⟩
  change D.step F (F.p (v + D.d i)) _ = _
  rw [D.turn]
  exact congrArg F.p (D.third_step v i)

theorem first (h : (D.graph F).Adj x y) : (D.graph F).Adj x (D.step F x y) := by
  obtain ⟨v,i,rfl,rfl⟩ := h
  rw [D.turn]
  exact D.edge F _ _

open scoped Fin.CommRing in
theorem around (x : V) (P : V → Prop) {y z : V}
    (hy : (D.graph F).Adj x y) (hz : (D.graph F).Adj x z)
    (hp : P y) (hs : ∀ w, (D.graph F).Adj x w → P w → P (D.step F x w)) : P z := by
  obtain ⟨v,rfl⟩ := F.onto x
  obtain ⟨i,rfl⟩ := (D.neighbours F v).mp hy
  obtain ⟨j,rfl⟩ := (D.neighbours F v).mp hz
  have move (n : ℕ) : P (D.atDir F v (i + (Nat.cast n : Fin 6))) := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have hh := hs _ (D.edge F _ _) ih
      rw [D.turn] at hh
      rwa [Nat.cast_succ, ← add_assoc]
  have h := move (j - i).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at h

end Directions

end SimpleGraph.Contacts
