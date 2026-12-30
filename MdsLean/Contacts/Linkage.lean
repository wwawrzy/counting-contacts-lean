/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.BranchTest

/-!
# Propagation in a vertex set and an edge leaving a component
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*}
  {G H T : SimpleGraph V} {U : SimpleGraph W}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {R A : Set V} {e : V → W}

/-- Preconnectedness in a form that also applies to the empty set. -/
def Linked (G : SimpleGraph V) (R : Set V) : Prop :=
  ∀ (P : V → Prop) (x y : V), x ∈ R → y ∈ R → P x →
    (∀ i j, i ∈ R → j ∈ R → G.Adj i j → P i → P j) → P y

theorem linked_iff : Linked G R ↔ (G.induce R).Preconnected := by
  constructor
  · intro h x y
    let P (i : V) := ∃ hi : i ∈ R, (G.induce R).Reachable x ⟨i,hi⟩
    have hy : P y := by
      refine h P x y x.property y.property ⟨x.property,Reachable.rfl⟩ ?_
      rintro i j hi hj he ⟨_,hr⟩
      exact ⟨hj,hr.trans (show (G.induce R).Adj ⟨i,hi⟩ ⟨j,hj⟩ from he).reachable⟩
    exact hy.choose_spec
  · intro h P x y hx hy px step
    let a : R := ⟨x,hx⟩
    let b : R := ⟨y,hy⟩
    have aux : ∀ w : R, Relation.ReflTransGen (G.induce R).Adj a w → P w.val := by
      intro w hw
      induction hw with
      | refl => exact px
      | @tail u v _ he ih => exact step u v u.property v.property he ih
    exact aux b ((reachable_iff_reflTransGen _ _).mp (h a b))

theorem Linked.image (h : Linked G R) (he : ∀ i j, i ∈ R → j ∈ R → G.Adj i j → U.Adj (e i) (e j)) :
    Linked U (e '' R) := by
  rintro P _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ hp step
  exact h (P ∘ e) i j hi hj hp fun a b ha hb hadj =>
    step _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (he a b ha hb hadj)

theorem Linked.bag (h : Linked G R) (hx : x ∈ R) : Bag G R :=
  { preconnected := linked_iff.mp h, nonempty := ⟨⟨x,hx⟩⟩ }

/-- The component reached from x by steps in R. The starting vertex
will always be supplied together with a proof that it lies in R. -/
def region (G : SimpleGraph V) (R : Set V) (x : V) : Set V :=
  {y | ∀ P : V → Prop, P x → (∀ i j, i ∈ R → j ∈ R → G.Adj i j → P i → P j) → P y}

theorem origin : x ∈ region G R x := fun _ h _ => h

theorem region_sub (hx : x ∈ R) : region G R x ⊆ R :=
  fun _ h => h (· ∈ R) hx (fun _ _ _ hj _ _ => hj)

theorem region_step (hx : x ∈ R) (hi : i ∈ region G R x) (hj : j ∈ R) (he : G.Adj i j) :
    j ∈ region G R x :=
  fun P hp step => step _ _ (region_sub hx hi) hj he (hi P hp step)

theorem region_linked (hx : x ∈ R) : Linked G (region G R x) := by
  intro P i j hi hj hp step
  have grow (Q : V → Prop) (h0 : Q x)
      (hs : ∀ a b, a ∈ region G R x → b ∈ region G R x → G.Adj a b → Q a → Q b)
      (u) (hu : u ∈ region G R x) : Q u := by
    refine (hu (fun a => a ∈ region G R x ∧ Q a) ⟨origin,h0⟩ ?_).2
    rintro a b _ hb he ⟨ha,hq⟩
    have hh := region_step hx ha hb he
    exact ⟨hh,hs _ _ ha hh he hq⟩
  apply grow P _ step j hj
  by_contra hn
  exact grow (fun a => ¬ P a) hn (fun a b ha hb he h1 h2 => h1 (step b a hb ha he.symm h2)) i hi hp

/-- The component of x after deleting y must have a neighbour at y. -/
theorem Linked.exit (h : Linked G R) (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    ∃ i ∈ region G (R \ {y}) x, G.Adj i y := by
  have h0 : x ∈ R \ {y} := ⟨hx,hne⟩
  by_contra hn
  have hh : y ∈ region G (R \ {y}) x := by
    refine h (· ∈ region G (R \ {y}) x) x y hx hy origin ?_
    intro i j _ hj he hi
    have hne' : j ≠ y := fun e => hn ⟨i,hi,e ▸ he⟩
    exact region_step h0 hi ⟨hj,hne'⟩ he
  exact (region_sub h0 hh).2 rfl

/-- Deleting fewer than k vertices leaves a preconnected graph. -/
def Robust (G : SimpleGraph V) (k : ℕ) :=
  ∀ S : Finset V, S.card < k → Linked G {i | i ∉ S}

end Wagner

end SimpleGraph.Contacts
