/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RingList

/-!
# Kernel-checked rotation certificates for small triangulations

Each vertex is given by its cyclic list of neighbours. A smaller
neighbour at every nonzero index certifies connectivity. The finite
tests below imply every field of Sphere, including the orbit condition.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace RingCode

variable {n : ℕ} {R : Fin n → List (Fin n)} {i j : Fin n}

/-- Read a triangular face from the ordered lists. -/
def next (R : Fin n → List (Fin n)) (i j : Fin n) := RingList.next (R i) j

/-- Finite checks for a single list and its darts. -/
def GoodAt (R : Fin n → List (Fin n)) (i : Fin n) : Prop :=
  i ∉ R i ∧ (R i).Nodup ∧ (i.val = 0 ∨ ∃ j ∈ R i, j.val < i.val) ∧
  ∀ j ∈ R i, i ∈ R j ∧ next R i j ∈ R j ∧ next R j (next R i j) = i

instance decGoodAt (R : Fin n → List (Fin n)) (i : Fin n) : Decidable (GoodAt R i) := by
  unfold GoodAt
  infer_instance

/-- Use a list sum so the size test reduces by computation. -/
def total (d : Fin n → ℕ) := ((List.finRange n).map d).sum

theorem total_eq (d : Fin n → ℕ) : total d = ∑ i, d i := by
  rw [total,← List.sum_toFinset d (List.nodup_finRange n),List.toFinset_finRange]

def Valid (R : Fin n → List (Fin n)) : Prop :=
  (∀ i, GoodAt R i) ∧ total (fun i => (R i).length) + 12 = 6 * n

instance decValid (R : Fin n → List (Fin n)) : Decidable (Valid R) := by
  unfold Valid
  infer_instance

namespace Valid

variable (H : Valid R)
include H

theorem dart (h : j ∈ R i) : i ∈ R j ∧ next R i j ∈ R j ∧ next R j (next R i j) = i :=
  (H.1 i).2.2.2 j h

omit H in
def graph (H : Valid R) : SimpleGraph (Fin n) where
  Adj i j := j ∈ R i
  symm _ _ h := (H.dart h).1
  loopless := ⟨fun i => (H.1 i).1⟩

theorem edge : H.graph.Adj i j ↔ j ∈ R i := Iff.rfl

theorem degree (i : Fin n) : (nbr H.graph i).card = (R i).length := by
  have he : nbr H.graph i = (R i).toFinset := by ext j; simp [H.edge]
  rw [he,List.toFinset_card_of_nodup (H.1 i).2.1]

theorem root (a : Fin n) (ha : a.val = 0) (i : Fin n) : H.graph.Reachable i a := by
  rcases (H.1 i).2.2.1 with h|⟨j,hj,hlt⟩
  · rw [Fin.ext (h.trans ha.symm)]
  · exact (H.edge.mpr hj).reachable.trans (root a ha j)
termination_by i.val

theorem connected : H.graph.Preconnected := by
  intro i j
  let a : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  exact (H.root a rfl i).trans (H.root a rfl j).symm

omit H in
/-- The sphere certificate derived from the finite checks. -/
def sphere (H : Valid R) : Sphere H.graph where
  next := next R
  first := by
    intro i j h
    have hh := (H.dart (H.dart h).2.1).2.1
    rw [(H.dart h).2.2] at hh
    exact (H.dart hh).1
  second h := (H.dart h).2.1
  face h := (H.dart h).2.2
  around i p _ _ hj hk hp hs := RingList.around (H.1 i).2.1 p hj hk hp hs
  connected := H.connected
  size := by
    simp_rw [H.degree,Fintype.card_fin]
    rw [← total_eq]
    exact H.2

end Valid

end RingCode

end SimpleGraph.Contacts
