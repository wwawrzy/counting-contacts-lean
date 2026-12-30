/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SmallSep

/-!
# Attaching the outside of a 2-separation to the first cut vertex
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

universe l

variable {V W : Type l} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {A B : Finset V}

omit [Fintype V] in
theorem without_one (h : Robust G 2) (x : V) : Linked G {i | i ≠ x} := by
  simpa only [mem_singleton] using h {x} (by simp)

namespace Divide

variable (P : Divide G A B {x,y})

include P
omit [Fintype V]

theorem first_in : x ∈ A := ((P.both x).mpr (by simp)).1

theorem second_in : y ∈ A := ((P.both y).mpr (by simp)).1

theorem entry (hi : i ∉ A) (hj : j ∈ A) (he : G.Adj i j) : j = x ∨ j = y := by
  have hb := ((P.edges _ _ he).resolve_left (fun h => hi h.1)).2
  simpa using (P.both j).mp ⟨hj,hb⟩

/-- Deleting x forces an edge from the other side to y. -/
theorem reaches_second (hg : Robust G 2) (hne : x ≠ y) : ∃ i ∉ A, G.Adj i y := by
  obtain ⟨z,_,hz⟩ := P.right
  have hn : z ≠ x := fun h => hz (h.symm ▸ P.first_in)
  by_contra hb
  apply (without_one hg x) (· ∉ A) z y hn hne.symm hz _ P.second_in
  intro i j _ hj he hi ha
  have h := (P.entry hi ha he).resolve_left hj
  exact hb ⟨i,hi,h ▸ he⟩

/-- Deleting y forces every component outside A to meet x. -/
theorem outside (hg : Robust G 2) (hne : x ≠ y) : Linked G {i | i ∉ A ∨ i = x} := by
  let R : Set V := {i | i ∉ A ∨ i = x}
  have grow (q : V → Prop) (s : ∀ i j, i ∈ R → j ∈ R → G.Adj i j → q i → q j)
      (hx : q x) (v) (hv : v ∈ R) : q v := by
    by_contra hq
    have hn : v ∉ A := (show v ∉ A ∨ v = x from hv).resolve_right (fun h => hq (h.symm ▸ hx))
    have hvy : v ≠ y := fun h => hn (h.symm ▸ P.second_in)
    have bad : x ∉ A ∧ ¬ q x := by
      refine without_one hg y (fun i => i ∉ A ∧ ¬ q i) v x hvy hne ⟨hn,hq⟩ ?_
      rintro i j _ hj he ⟨hi,hqi⟩
      have hj' : j ∈ R := by
        by_cases ha : j ∈ A
        · exact Or.inr ((P.entry hi ha he).resolve_right hj)
        · exact Or.inl ha
      have hqj : ¬ q j := fun h => hqi (s _ _ hj' (.inl hi) he.symm h)
      exact ⟨fun ha => hqj (((P.entry hi ha he).resolve_right hj).symm ▸ hx),hqj⟩
    exact bad.2 hx
  intro q i j hi hj hq s
  apply grow q s _ j hj
  by_contra hn
  exact grow (fun a => ¬ q a) (fun u v hu hv he h1 h2 => h1 (s v u hv hu he.symm h2))
    hn i hi hq

end Divide

end Wagner

end SimpleGraph.Contacts
