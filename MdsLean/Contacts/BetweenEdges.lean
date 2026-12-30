/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Arcs

/-!
# Edges between disjoint sets

E(X,Y) consists of unordered edges. When X and Y are disjoint, orienting
each such edge from X to Y is unique. Its cardinality is therefore the
directed incidence count used in the degree identities.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {V : Type} (G : SimpleGraph V) (X Y : Finset V)

/-- The undirected edge set E(X,Y). -/
def edgesBetween : Finset (Sym2 V) :=
  X.biUnion fun x => (withinSet G Y x).image fun y => s(x, y)

theorem mem_edgesBetween {x y : V} :
    s(x, y) ∈ edgesBetween G X Y ↔
      G.Adj x y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y)) := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := mem_biUnion.mp h
    obtain ⟨j, hj, eq⟩ := mem_image.mp e
    obtain ⟨mem, edge⟩ := mem_within.mp hj
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨edge, .inl ⟨hi, mem⟩⟩
    exact ⟨edge.symm, .inr ⟨hi, mem⟩⟩
  rintro ⟨h, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, mem_within.mpr ⟨hy, h⟩, rfl⟩⟩
  exact mem_biUnion.mpr ⟨y, hy, mem_image.mpr
    ⟨x, mem_within.mpr ⟨hx, h.symm⟩, Sym2.eq_iff.mpr (.inr ⟨rfl, rfl⟩)⟩⟩

theorem edgesBetween_card (h : Disjoint X Y) : (edgesBetween G X Y).card = arcs G X Y := by
  rw [edgesBetween, card_biUnion]
  · refine sum_congr rfl fun x _ => card_image_of_injective _ ?_
    intro y z e
    exact (Sym2.eq_iff.mp e).elim (fun p => p.2) (fun p => p.2.trans p.1)
  intro x hx z hz ne
  refine Finset.disjoint_left.mpr ?_
  intro e he he'
  obtain ⟨u, hu, rfl⟩ := mem_image.mp he
  obtain ⟨v, hv, eq⟩ := mem_image.mp he'
  rcases Sym2.eq_iff.mp eq with p | p
  · exact ne p.1.symm
  exact Finset.disjoint_left.mp h hz (p.1.symm ▸ (mem_within.mp hu).1)

end SimpleGraph.Contacts
