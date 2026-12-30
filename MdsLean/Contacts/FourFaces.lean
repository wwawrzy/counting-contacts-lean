/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Quadrilaterals

/-!
# The local data for drawing diagonals in quadrilaterals

A deleted vertex y has four neighbors in X. At each of the four corners,
exactly one incident boundary edge has both ends in the same part.
This is the only information about the cyclic order of the labels needed
for the surgery. The hypothesis on the partition of X prevents a repeated
diagonal as well as a diagonal that is already an edge.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*} [Fintype V] {T : SimpleGraph V} {f : V → C} {X : Finset V}
  {x y : V}

structure FourFaces (T : SimpleGraph V) (f : V → C) (X : Finset V) where
  S : Sphere T
  at_least_four : 4 ≤ Fintype.card V
  link_in_X : ∀ {y x}, y ∉ X → T.Adj y x → x ∈ X
  unique : ∀ {x}, x ∈ X → Set.InjOn f (↑(other T f X x) : Set V)
  previous : ∀ {y x}, y ∈ quads T X → T.Adj y x →
    (x ∉ S.equalPairs f y ↔ S.next x y ∈ S.equalPairs f y)

namespace FourFaces

variable (E : FourFaces T f X)

theorem no_next (hy : y ∈ quads T X) (hx : x ∈ E.S.equalPairs f y) :
    E.S.next y x ∉ E.S.equalPairs f y := by
  have he := mem_nbr.mp (mem_filter.mp hx).1
  apply (E.previous hy (E.S.first he)).mpr
  rwa [E.S.back he]

/-- The two starts of marked sides are opposite vertices of the quadrilateral. -/
theorem opposite (hy : y ∈ quads T X) (hx : x ∈ E.S.equalPairs f y) :
    E.S.opp y x ∈ E.S.equalPairs f y := by
  have he := mem_nbr.mp (mem_filter.mp hx).1
  by_contra hn
  have hp := (E.previous hy (E.S.adj_opp he)).mp hn
  unfold Sphere.opp at hp
  rw [E.S.back (E.S.first he)] at hp
  exact E.no_next hy hx hp

/-- Exactly two of the four vertices start a side whose ends lie in one part. -/
theorem starts_two (hy : y ∈ quads T X) : (E.S.equalPairs f y).card = 2 := by
  let A := E.S.equalPairs f y
  let B := nbr T y \ A
  have adj {x} (hx : x ∈ A) := mem_nbr.mp (mem_filter.mp hx).1
  have eq : B.card = A.card := by
    refine card_bij' (fun x _ => E.S.next x y) (fun x _ => E.S.next y x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨he, hn⟩ := mem_sdiff.mp hx
      exact (E.previous hy (mem_nbr.mp he)).mp hn
    · intro x hx
      refine mem_sdiff.mpr ⟨mem_nbr.mpr (E.S.first (adj hx)), ?_⟩
      apply (E.previous hy (E.S.first (adj hx))).mpr
      rwa [E.S.back (adj hx)]
    · intro x hx
      exact E.S.face (mem_nbr.mp (mem_sdiff.mp hx).1).symm
    exact fun x hx => E.S.back (adj hx)
  have size : B.card + A.card = 4 :=
    (card_sdiff_add_card_eq_card (show A ⊆ nbr T y from filter_subset _ _)).trans (mem_quads.mp hy).2
  change A.card = 2
  omega

end FourFaces

end SimpleGraph.Contacts
