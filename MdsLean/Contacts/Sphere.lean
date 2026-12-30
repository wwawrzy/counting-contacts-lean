/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Arcs

/-!
# Oriented triangulations

The value next x y is the successor of y on the link of x. Traversing the
three darts of the face on one side of xy gives xy, yz and zx. Ring closure
expresses that the link has only one orbit. The size equation is Euler's
formula for a triangular embedding on the sphere. The same description
includes the two faces of a triangle on three vertices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V}

/-- A coherently oriented simple triangulation of the sphere. The value
of next away from darts is immaterial. -/
structure Sphere (T : SimpleGraph V) where
  next : V → V → V
  first : ∀ {x y}, T.Adj x y → T.Adj x (next x y)
  second : ∀ {x y}, T.Adj x y → T.Adj y (next x y)
  face : ∀ {x y}, T.Adj x y → next y (next x y) = x
  around : ∀ (x : V) (p : V → Prop) {y z}, T.Adj x y → T.Adj x z →
    p y → (∀ w, T.Adj x w → p w → p (next x w)) → p z
  connected : T.Preconnected
  size : (∑ x, (nbr T x).card) + 12 = 6 * Fintype.card V

namespace Sphere

variable (S : Sphere T) {x y z : V}

theorem back (h : T.Adj x y) : S.next (S.next x y) x = y := by
  have hh := S.face (S.second h)
  rwa [S.face h] at hh

theorem next_inj (ha : T.Adj x y) (hb : T.Adj x z) (e : S.next x y = S.next x z) :
    y = z := by
  rw [← S.back ha, ← S.back hb, e]

theorem next_distinct (h : T.Adj x y) :
    S.next x y ≠ x ∧ S.next x y ≠ y :=
  ⟨(S.first h).ne.symm, (S.second h).ne.symm⟩

/-- A link which returns after two steps contains only those two vertices. -/
theorem two_cycle (h : T.Adj x y) (e : S.next x y = S.next y x)
    {w : V} (hw : T.Adj x w) : w = y ∨ w = S.next x y := by
  refine S.around x (fun u => u = y ∨ u = S.next x y) h hw (.inl rfl) ?_
  rintro u _ (rfl | rfl)
  · exact .inr rfl
  · exact .inl (e ▸ S.face h.symm)

/-- With a fourth vertex the two faces incident to an edge have different
third vertices. Otherwise all three links close inside that triangle. -/
theorem distinct (hn : 4 ≤ Fintype.card V) (h : T.Adj x y) :
    S.next x y ≠ S.next y x := by
  intro e
  let t := S.next x y
  have ht : T.Adj t x := (S.first h).symm
  have et : S.next t x = S.next x t := by
    exact (S.back h).trans ((congrArg (S.next x) e).trans (S.face h.symm)).symm
  have close : ∀ u v, u ∈ ({x, y, t} : Finset V) → T.Adj u v → v ∈ ({x, y, t} : Finset V) := by
    intro u v hu hv
    simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · exact .inr (S.two_cycle h e hv)
    · rcases S.two_cycle h.symm e.symm hv with h1 | h2
      · exact .inl h1
      · exact .inr (.inr (h2.trans e.symm))
    · rcases S.two_cycle ht et hv with h1 | h2
      · exact .inl h1
      · exact .inr (.inl (h2.trans (S.back h)))
  have sub : (univ : Finset V) ⊆ {x, y, t} := by
    intro v _
    have hr := (reachable_iff_reflTransGen x v).mp (S.connected x v)
    induction hr with
    | refl => simp
    | tail _ ha ih => exact close _ _ (ih (mem_univ _)) ha
  have hc := card_le_card sub
  rw [card_univ] at hc
  have ha := card_insert_le x ({y, t} : Finset V)
  have hb := card_insert_le y ({t} : Finset V)
  rw [card_singleton] at hb
  omega

include S

theorem sides (hn : 4 ≤ Fintype.card V) : TwoSides T := by
  intro x y he
  have h : ({S.next x y, S.next y x} : Finset V) ⊆ nbr T x ∩ nbr T y := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨mem_nbr.mpr (S.first he), mem_nbr.mpr (S.second he)⟩
    · exact mem_inter.mpr ⟨mem_nbr.mpr (S.second he.symm), mem_nbr.mpr (S.first he.symm)⟩
  have hh := card_le_card h
  rwa [card_pair (S.distinct hn he)] at hh

theorem completion {G : SimpleGraph V} (h : G ≤ T) (hn : 4 ≤ Fintype.card V) :
    Completion G T :=
  ⟨h, S.sides hn, S.size.le⟩

theorem min_three (hn : 4 ≤ Fintype.card V) (x : V) : 3 ≤ (nbr T x).card := by
  have hn' : 1 < Fintype.card V := by omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn'
  obtain ⟨y, hy⟩ := S.connected.exists_adj_of_nontrivial x
  have h := S.sides hn x y hy
  have sub : insert y (nbr T x ∩ nbr T y) ⊆ nbr T x :=
    insert_subset (mem_nbr.mpr hy) inter_subset_left
  have hc := card_le_card sub
  rw [card_insert_of_notMem (by simp)] at hc
  omega

end Sphere

end SimpleGraph.Contacts
