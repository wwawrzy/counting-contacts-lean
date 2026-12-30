/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.BranchTest

/-!
# Branch sets cut out by marked vertices on a cycle
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*}
  {G H T : SimpleGraph V} {U : SimpleGraph W}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

/-- Half-open intervals assign every intervening vertex to the preceding mark. -/
def segment (p : ℕ → V) (a b : ℕ) : Set V := {x | ∃ i, a ≤ i ∧ i < b ∧ p i = x}

structure Circuit (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ {i j}, i < n → j < n → p i = p j → i = j
  step : ∀ i, G.Adj (p i) (p (i+1))
  close : p n = p 0

variable {p : ℕ → V}

theorem head_mem (p : ℕ → V) (h : a < b) : p a ∈ segment p a b := ⟨a,le_rfl,h,rfl⟩

theorem avoids (hu : ∀ i, x ≠ p i) (a b : ℕ) : x ∉ segment p a b := by
  rintro ⟨i,_,_,he⟩
  exact hu i he.symm

theorem enter (hu : ∀ i, x ≠ p i) (h : a < b) (he : G.Adj x (p a)) :
    Across G {x} (segment p a b) := into (avoids hu a b) (head_mem p h) he

namespace Circuit

variable (R : Circuit G n p)
include R

theorem bag (h : a < b) : Bag G (segment p a b) := by
  rw [Bag,connected_iff_exists_forall_reachable]
  let q (i) (ha : a ≤ i) (hb : i < b) : segment p a b := ⟨p i,i,ha,hb,rfl⟩
  refine ⟨q a le_rfl h,?_⟩
  rintro ⟨_,i,ha,hb,rfl⟩
  change (G.induce (segment p a b)).Reachable (q a le_rfl h) (q i ha hb)
  induction i, ha using Nat.le_induction with
  | base => exact Reachable.rfl
  | succ i hi ih =>
    have he : (G.induce (segment p a b)).Adj (q i hi (by omega)) (q (i+1) (by omega) hb) :=
      R.step i
    exact (ih (by omega)).trans he.reachable

theorem separate (h : b ≤ c) (hd : d ≤ n) : Disjoint (segment p a b) (segment p c d) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,_,hi,rfl⟩ ⟨j,hj,hj',he⟩
  have := R.inj (by omega : j < n) (by omega : i < n) he
  omega

theorem between (ha : a < b) (hb : b < c) (hc : c ≤ n) :
    Across G (segment p a b) (segment p b c) := by
  have he := R.step (b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at he
  exact ⟨R.separate le_rfl hc,p (b-1),⟨b-1,by omega,by omega,rfl⟩,_,head_mem p hb,he⟩

theorem closing (ha : 0 < a) (hb : a ≤ b) (hn : b < n) :
    Across G (segment p b n) (segment p 0 a) := by
  have he := R.step (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),R.close] at he
  exact ⟨(R.separate hb le_rfl).symm,p (n-1),⟨n-1,by omega,by omega,rfl⟩,_,head_mem p ha,he⟩

end Circuit

end Wagner

end SimpleGraph.Contacts
