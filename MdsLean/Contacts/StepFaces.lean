/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Slots

/-!
# Lemma 3.5. Coherent orientation of the new triangular faces

Each old face away from the deleted vertices keeps its three cyclic steps.
A start a at a deleted vertex y determines the oriented triangle a,b,c,
where b and c follow a around y. Its three steps use respectively a diagonal
as target, one omitted position, and a diagonal as source.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {X : Finset V}
  {x y z u v w a b c : V}

namespace FourFaces

variable (E : FourFaces T f X)

/-- The three local rotations of the new face bounded by two old sides
and a diagonal. -/
theorem new_triangle (h : E.Start a y) :
    E.Step a (E.S.next y a) (E.S.opp y a) ∧
    E.Step (E.S.next y a) (E.S.opp y a) a ∧
    E.Step (E.S.opp y a) a (E.S.next y a) := by
  let b := E.S.next y a
  let c := E.S.opp y a
  have ha := E.start_adj h
  have hb : T.Adj y b := E.S.first ha
  have hc : T.Adj y c := E.S.adj_opp ha
  have hab : T.Adj a b := E.S.second ha
  have hbc : T.Adj b c := E.S.second hb
  have la : a ∈ live T X := mem_live (E.start_X h)
  have lb : b ∈ live T X := mem_live (E.link_in_X (mem_quads.mp h.1).1 hb)
  have lc : c ∈ live T X := mem_live (E.start_X (E.start_opp h))
  have hs : E.Start c y := E.start_opp h
  have g : E.Gap b y := ⟨h.1, fun h' => E.no_next h.1 h.2 h'.2⟩
  refine ⟨⟨b, y, ⟨hab, .inl ⟨lb, rfl⟩⟩, ⟨ha.symm, .inr ⟨h, rfl⟩⟩,
    .inl (E.S.face ha).symm⟩, ?_, ?_⟩
  · have e : E.S.next b c = y := E.S.face hb
    refine ⟨c, a, ⟨hbc, .inl ⟨lc, rfl⟩⟩, ⟨hab.symm, .inl ⟨la, rfl⟩⟩, .inr ?_⟩
    rw [Sphere.opp, e]
    exact ⟨g, (E.S.back ha).symm⟩
  · exact ⟨y, b, ⟨hc.symm, .inr ⟨hs, (E.start_inv h).symm⟩⟩,
      ⟨hbc.symm, .inl ⟨lb, rfl⟩⟩, .inl (E.S.back hb).symm⟩

/-- All surviving steps are on oriented triangular faces. -/
theorem step_rotate (lx : x ∈ live T X) (h : E.Step x u v) : E.Step u v x := by
  obtain ⟨y, z, ⟨he, hu⟩, ⟨hz, hv⟩, hstep⟩ := h
  rcases hstep with rfl | ⟨hg, rfl⟩
  · rcases hu with ⟨ly, rfl⟩ | ⟨hy, rfl⟩
    · rcases hv with ⟨lz, rfl⟩ | ⟨hs, rfl⟩
      · exact ⟨_, x, ⟨E.S.second he, .inl ⟨lz, rfl⟩⟩, ⟨he.symm, .inl ⟨lx, rfl⟩⟩,
          .inl (E.S.face he).symm⟩
      · have hh := (E.new_triangle hs).2.1
        rwa [E.S.back he] at hh
    · have hly := E.link_in_X (mem_quads.mp hy.1).1 (E.S.second he)
      rcases hv with ⟨_, rfl⟩ | ⟨hs, _⟩
      · have hh := (E.new_triangle (E.start_opp hy)).1
        rw [E.start_inv hy, E.S.four_step E.at_least_four he.symm (mem_quads.mp hy.1).2] at hh
        exact hh
      · exact ((mem_quads.mp hs.1).1 hly).elim
  · let t := E.S.next x y
    have ht := E.S.first he
    have hn := (mem_quads.mp hg.1).1
    have hly := E.link_in_X hn (E.S.second he).symm
    have hlz := E.link_in_X hn (E.S.second ht)
    rcases hu with ⟨_, rfl⟩ | ⟨hs, _⟩
    · rcases hv with ⟨_, rfl⟩ | ⟨hs, _⟩
      · have hp := (E.previous hg.1 ht.symm).mp (fun h => hg.2 ⟨hg.1, h⟩)
        have hst : E.Start (E.S.next x t) t := ⟨hg.1, hp⟩
        have hh := (E.new_triangle hst).2.2
        have h1 : E.S.next t (E.S.next x t) = x := E.S.face ht
        have h2 := E.S.back he
        rw [Sphere.opp, h1, h2] at hh
        exact hh
      · exact ((mem_quads.mp hs.1).1 hlz).elim
    · exact ((mem_quads.mp hs.1).1 hly).elim

end FourFaces

end SimpleGraph.Contacts
