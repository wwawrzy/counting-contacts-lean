/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SewnLinks
import MdsLean.Contacts.OpenCone

/-!
# Matching indexed boundary cycles

A boundary is indexed by a cyclic sequence of m vertices. The same
sequence prescribes lower bounds on degrees before gluing. A forward
and a backward indexing can be matched position by position.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z M : Type} [Fintype W] [Fintype Z] [Fintype M]
  {G : SimpleGraph W} {H : SimpleGraph Z} {U : SimpleGraph M}
  {A : Disk G} {B : Disk H} {f : W → M} {g : Z → M}
  {m : ℕ} [NeZero m] {P Q : Fin m → ℕ} {x : Fin m → W} {y : Fin m → Z}
  {X : Finset W} {Y : Finset Z} {r a b w h : ℕ} {rev : Bool}

/-- Label a boundary cycle, optionally going backwards along the rim. -/
structure Port (A : Disk G) (rev : Bool) (P : Fin m → ℕ) (x : Fin m → W) : Prop where
  inj : Function.Injective x
  boundary : ∀ i, i ∈ A.rim ↔ ∃ j, x j = i
  turn : ∀ j, (if rev then A.bw (x j) else A.fw (x j)) = x (j + 1)
  degree : ∀ j, P j ≤ (nbr G (x j)).card

namespace Port

theorem mem (D : Port A rev P x) (j : Fin m) : x j ∈ A.rim :=
  (D.boundary _).mpr ⟨_,rfl⟩

theorem length (D : Port A rev P x) : A.rim.card = m := by
  have he : A.rim = univ.image x := by ext i; simp [D.boundary]
  rw [he,card_image_of_injective _ D.inj,card_univ,Fintype.card_fin]

theorem match_order (L : Port A true P x) (R : Port B false Q y) :
    ∃ e, MatchRims A B e ∧ ∀ j, e (y j) = x j := by
  let e := fun u => x (Function.invFun y u)
  have he (j) : e (y j) = x j := congrArg x (Function.leftInverse_invFun R.inj j)
  refine ⟨e,⟨?_,?_,?_,?_⟩,he⟩
  · intro u _
    exact L.mem _
  · intro u hu v hv h
    obtain ⟨i,rfl⟩ := (R.boundary u).mp hu
    obtain ⟨j,rfl⟩ := (R.boundary v).mp hv
    rw [he,he] at h
    rw [L.inj h]
  · intro u hu
    obtain ⟨i,rfl⟩ := (L.boundary u).mp hu
    exact ⟨_,R.mem i,he i⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := (R.boundary u).mp hu
    have hl : A.bw (x i) = x (i + 1) := L.turn i
    have hr : B.fw (y i) = y (i + 1) := R.turn i
    rw [hr,he,he,hl]

theorem glue (L : Port A true P x) (R : Port B false Q y) :
    ∃ (M : Type) (_ : Fintype M) (U : SimpleGraph M) (f : W → M) (g : Z → M),
      Sewn A B f g U ∧ ∀ j, f (x j) = g (y j) := by
  obtain ⟨e,J,he⟩ := L.match_order R
  exact ⟨_,inferInstance,_,_,_,J.seam.paste,fun j =>
    MatchRims.coincide.mpr ⟨R.mem j,(he j).symm⟩⟩

end Port

/-- Required degrees on the other side of a seam. -/
def complement (r : ℕ) (P : Fin m → ℕ) (j : Fin m) := r + 2 - P j

/-- Selected interior vertices already reach the desired threshold. -/
def ReadyInside (A : Disk G) (r : ℕ) (X : Finset W) :=
  ∀ i ∈ X, i ∉ A.rim ∧ r ≤ (nbr G i).card

/-- A capped end of a tube. The two counts omit the m boundary vertices. -/
def Cap (r : ℕ) (rev : Bool) (P : Fin m → ℕ) (w h : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (A : Disk G) (x : Fin m → W) (X : Finset W),
    Port A rev P x ∧ ReadyInside A r X ∧ Fintype.card W = w + m ∧ X.card = h

end SimpleGraph.Contacts
