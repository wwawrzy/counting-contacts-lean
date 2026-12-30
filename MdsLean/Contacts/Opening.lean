/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RingGap
import MdsLean.Contacts.LinkSplit
import MdsLean.Contacts.Embedding

/-!
# Reversing the contraction of an edge across two closed arcs
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {p : ℕ → V} {e : V → W} {v₁ v₂ : W}

/-- The vertex o of G represents the edge e(o)v₂ in U. -/
structure Opening (G : SimpleGraph V) (o : V) (U : SimpleGraph W)
    (e : V → W) (v₂ : W) : Prop where
  inj : Function.Injective e
  ne : ∀ i, e i ≠ v₂
  cover : ∀ w, w = v₂ ∨ ∃ i, e i = w
  edge : U.Adj (e o) v₂
  away : ∀ i j, i ≠ o → j ≠ o → (G.Adj i j ↔ U.Adj (e i) (e j))
  near : ∀ i, i ≠ o → (G.Adj o i ↔ U.Adj (e o) (e i) ∨ U.Adj v₂ (e i))

namespace Opening

variable (A : Opening G o U e v₂)

def left (A : Opening G o U e v₂) (i : V) := i ≠ o ∧ U.Adj (e o) (e i)

def right (A : Opening G o U e v₂) (i : V) := i ≠ o ∧ U.Adj v₂ (e i)

def lift (A : Opening G o U e v₂) (i : Option V) := i.elim v₂ e

theorem bijective : Function.Bijective A.lift := by
  constructor
  · rintro (_|i) (_|j) h
    · rfl
    · exact (A.ne j h.symm).elim
    · exact (A.ne i h).elim
    · exact congrArg some (A.inj h)
  · intro w
    rcases A.cover w with rfl|⟨i,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

theorem left_adj (h : A.left i) : G.Adj o i := (A.near i h.1).mpr (.inl h.2)

theorem right_adj (h : A.right i) : G.Adj o i := (A.near i h.1).mpr (.inr h.2)

theorem two_marks {v w : W} (h : U.Adj v w) (hd : 3 ≤ (nbr U v).card)
    (hi : ∀ u, U.Adj v u → u ≠ w → ∃ j, j ≠ o ∧ e j = u) :
    Two (fun j => j ≠ o ∧ U.Adj v (e j)) := by
  have hh := card_erase_add_one (mem_nbr.mpr h)
  obtain ⟨i,hi',j,hj',hne⟩ := one_lt_card.mp (show 1 < ((nbr U v).erase w).card by omega)
  obtain ⟨hiw,hei⟩ := mem_erase.mp hi'
  obtain ⟨hjw,hej⟩ := mem_erase.mp hj'
  obtain ⟨a,ha,rfl⟩ := hi i (mem_nbr.mp hei) hiw
  obtain ⟨b,hb,rfl⟩ := hi j (mem_nbr.mp hej) hjw
  exact ⟨a,b,⟨ha,mem_nbr.mp hei⟩,⟨hb,mem_nbr.mp hej⟩,fun h => hne (congrArg e h)⟩

theorem left_two (hd : 3 ≤ (nbr U (e o)).card) : Two A.left := by
  apply two_marks A.edge hd
  intro u hu hne
  obtain ⟨i,rfl⟩ := (A.cover u).resolve_left hne
  exact ⟨i,fun h => hu.ne (congrArg e h.symm),rfl⟩

theorem right_two (hd : 3 ≤ (nbr U v₂).card) : Two A.right := by
  apply two_marks A.edge.symm hd
  intro u hu hne
  obtain ⟨i,rfl⟩ := (A.cover u).resolve_left hu.ne.symm
  exact ⟨i,fun h => hne (congrArg e h),rfl⟩

theorem split_plane (h : G ≤ T) (R : Tour S o n p) (L : Gap p n k A.left A.right) :
    Plane U := by
  obtain ⟨B,D,E⟩ := R.split L.pos L.short
  let f := Equiv.ofBijective A.lift A.bijective
  have hl (i) (hi : A.left i) : B.Adj (some o) (some i) := by
    obtain ⟨j,hj,rfl⟩ := R.cover (h (A.left_adj hi))
    rcases L.rest _ hj hi with rfl|hh
    · rw [← E.fixed]
      exact D.xb
    · exact E.rest j hh hj
  have hr (i) (hi : U.Adj v₂ (e i)) : B.Adj none (some i) := by
    by_cases he : i = o
    · rw [he]; exact D.edge.symm
    have hh : A.right i := ⟨he,hi⟩
    obtain ⟨j,hj,rfl⟩ := R.cover (h (A.right_adj hh))
    exact E.first j (L.first _ hj hh)
  apply D.S.plane.pull f.symm
  intro i j
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  rw [f.symm_apply_apply,f.symm_apply_apply]
  rintro he
  cases i with
  | none =>
    cases j with
    | none => exact (U.irrefl he).elim
    | some j => exact hr j he
  | some i =>
    cases j with
    | none => exact (hr i he.symm).symm
    | some j =>
      change U.Adj (e i) (e j) at he
      by_cases hi : i = o
      · subst i
        exact hl _ ⟨fun h => he.ne (congrArg e h.symm),he⟩
      by_cases hj : j = o
      · subst j
        exact (hl _ ⟨hi,he.symm⟩).symm
      exact E.kept _ _ hi hj (h ((A.away i j hi hj).mpr he))

end Opening

end Wagner

end SimpleGraph.Contacts
