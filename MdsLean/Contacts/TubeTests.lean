/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Belt
import MdsLean.Contacts.RingCode

/-!
# Tests for capped ends and belts from lists of neighbours

All input data are finite. The graph itself and the proof of its
embedding are reconstructed from the rotations. No result from the
search for the lists is needed to justify their use.
-/

open Finset
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace RingCode

variable {n m r a w : ℕ} [NeZero m] {R : Fin n → List (Fin n)} {rev : Bool}
  {P Q : Fin m → ℕ} {x y : Fin m → Fin n} {o v : Fin n} {X : List (Fin n)}

/-- Local tests at a cone vertex. The degree includes the cone edge. -/
def LinkTest (R : Fin n → List (Fin n)) (rev : Bool) (P : Fin m → ℕ) (o : Fin n)
    (x : Fin m → Fin n) : Prop :=
  (∀ i j, x i = x j → i = j) ∧ (∀ i, i ∈ R o ↔ ∃ j, x j = i) ∧
  (∀ j, (if rev then next R (x j) o else next R o (x j)) = x (j + 1)) ∧
  (∀ i ∈ R o, ∀ j ∈ R o, j ∈ R i → j = next R o i ∨ j = next R i o) ∧
  ∀ j, P j + 1 ≤ (R (x j)).length

set_option synthInstance.maxSize 512 in
instance decLinkTest (R : Fin n → List (Fin n)) (rev : Bool) (P : Fin m → ℕ) (o : Fin n)
    (x : Fin m → Fin n) : Decidable (LinkTest R rev P o x) := by
  unfold LinkTest
  infer_instance

theorem LinkTest.pole (H : Valid R) (L : LinkTest R rev P o x) :
    Pole H.graph H.sphere.next rev P o x := by
  obtain ⟨hi,hb,ht,hc,hd⟩ := L
  exact ⟨fun _ _ => hi _ _,hb,ht,fun i j he hf => hc i he j hf,
    fun j => by rw [H.degree]; exact hd j⟩

/-- Count vertices only off the closed star. -/
def InsideTest (R : Fin n → List (Fin n)) (o : Fin n) (r : ℕ) (X : List (Fin n)) : Prop :=
  X.Nodup ∧ ∀ i ∈ X, i ≠ o ∧ i ∉ R o ∧ r ≤ (R i).length

instance decInsideTest (R : Fin n → List (Fin n)) (o : Fin n) (r : ℕ) (X : List (Fin n)) :
    Decidable (InsideTest R o r X) := by
  unfold InsideTest
  infer_instance

theorem InsideTest.remote (H : Valid R) (L : InsideTest R o r X) :
    Remote H.graph o X.toFinset :=
  fun i hi => let e := L.2 i (List.mem_toFinset.mp hi); ⟨e.1,e.2.1⟩

theorem InsideTest.degree (H : Valid R) (L : InsideTest R o r X) :
    ∀ i ∈ X.toFinset, r ≤ (nbr H.graph i).card := by
  intro i hi
  rw [H.degree]
  exact (L.2 i (List.mem_toFinset.mp hi)).2.2

/-- A single finite certificate suffices for a capped end. -/
theorem cap (R : Fin n → List (Fin n)) (o : Fin n) (x : Fin m → Fin n) (X : List (Fin n))
    (h : Valid R ∧ LinkTest R rev P o x ∧ InsideTest R o r X ∧
      4 ≤ n ∧ n = w + m + 1 ∧ X.length = a) : Cap r rev P w a := by
  obtain ⟨H,L,I,hn,hw,ha⟩ := h
  exact (L.pole H).cap (by simpa) (I.remote H) (I.degree H)
    (by simpa) ((List.toFinset_card_of_nodup I.1).trans ha)

/-- Two separated cone vertices give an annulus with indexed boundaries. -/
theorem belt (R : Fin n → List (Fin n)) (o v : Fin n) (x y : Fin m → Fin n)
    (rev : Bool) (X : List (Fin n))
    (h : Valid R ∧ LinkTest R false (complement r P) o x ∧ LinkTest R rev Q v y ∧
      (v ≠ o ∧ v ∉ R o ∧ ∀ i ∈ R v, i ∉ R o) ∧ InsideTest R o r X ∧ InsideTest R v r X ∧
      5 ≤ n ∧ n = w + m + 2 ∧ X.length + m = a) : Belt r P Q w a := by
  obtain ⟨H,L,A,E,I,J,hn,hw,ha⟩ := h
  refine (L.pole H).belt (A.pole H) E (by simpa) (I.remote H) (J.remote H) (I.degree H)
    (by simpa) ?_
  rwa [List.toFinset_card_of_nodup I.1]

end RingCode

end SimpleGraph.Contacts
