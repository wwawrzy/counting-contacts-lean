/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Rename

/-!
# Collapsing the two faces at an edge

The map identifies exactly the endpoints x and y. When they have no other
common neighbours, each remaining directed edge has exactly one surviving
lift. The list of six lost darts is also used in Euler's formula.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

open Flip

/-- Kernel of a single vertex identification. -/
def Joins (p : V → C) (x y : V) : Prop :=
  ∀ i j, p i = p j ↔ i = j ∨ cut x y i j

variable {T : SimpleGraph V} {x y i j k l : V} {p : V → C}

theorem Joins.eq (h : Joins p x y) : p x = p y :=
  (h x y).mpr (.inr (.inl ⟨rfl, rfl⟩))

theorem Joins.cut_iff (h : Joins p x y) (ha : T.Adj i j) :
    p i = p j ↔ cut x y i j := by rw [h, or_iff_right ha.ne]

variable [Fintype V]

/-- An edge in a triangulation with at least four vertices, together with
a label map merging its two endpoints and no other pair of vertices. -/
structure Merge (T : SimpleGraph V) (x y : V) (p : V → C) where
  S : Sphere T
  edge : T.Adj x y
  large : 4 ≤ Fintype.card V
  kernel : Joins p x y

namespace Merge

variable (M : Merge T x y p)

def a : V := M.S.next x y
def b : V := M.S.next y x

theorem xa : T.Adj x M.a := M.S.first M.edge
theorem ya : T.Adj y M.a := M.S.second M.edge
theorem xb : T.Adj x M.b := M.S.second M.edge.symm
theorem yb : T.Adj y M.b := M.S.first M.edge.symm
theorem ab : M.a ≠ M.b := M.S.distinct M.large M.edge

def clean : Prop := ∀ w, T.Adj x w → T.Adj y w → w = M.a ∨ w = M.b

def lost : Finset (V × V) :=
  {(x, y), (y, x), (M.a, x), (M.b, y), (y, M.a), (x, M.b)}

theorem lost_card : M.lost.card = 6 := by
  simp [lost, card_insert_of_notMem, M.edge.ne, M.edge.ne.symm,
    M.xa.ne, M.xa.ne.symm, M.ya.ne, M.ya.ne.symm, M.xb.ne, M.xb.ne.symm,
    M.yb.ne, M.yb.ne.symm, M.ab]

theorem lost_iff : (i, j) ∈ M.lost ↔ T.Adj i j ∧ ¬ M.S.survives p i j := by
  simp only [lost, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨M.edge, fun h => h.2.1 M.kernel.eq⟩
    · exact ⟨M.edge.symm, fun h => h.2.1 M.kernel.eq.symm⟩
    · exact ⟨M.xa.symm, fun h => h.2.2.1 (by rw [a, M.S.back M.edge, M.kernel.eq])⟩
    · exact ⟨M.yb.symm, fun h => h.2.2.1 (by rw [b, M.S.back M.edge.symm, M.kernel.eq])⟩
    · exact ⟨M.ya, fun h => h.2.2.2 (by rw [a, M.S.face M.edge, M.kernel.eq])⟩
    · exact ⟨M.xb, fun h => h.2.2.2 (by rw [b, M.S.face M.edge.symm, M.kernel.eq])⟩
  · rintro ⟨he, hn⟩
    rcases classifyCut M.S x y he with ⟨hi, hj, hk⟩ | h
    · exact (hn ⟨he, mt (M.kernel.cut_iff he).mp hi,
        mt (M.kernel.cut_iff (M.S.second he)).mp hj,
        mt (M.kernel.cut_iff (M.S.first he).symm).mp hk⟩).elim
    · exact h

theorem kept (he : T.Adj i j) (hn : (i, j) ∉ M.lost) : M.S.survives p i j :=
  of_not_not fun h => hn (M.lost_iff.mpr ⟨he, h⟩)

theorem survives_xa : M.S.survives p x M.a :=
  M.kept M.xa (by simp [lost, M.edge.ne, M.ya.ne.symm, M.xa.ne, M.xb.ne, M.ab])

theorem survives_yb : M.S.survives p y M.b :=
  M.kept M.yb (by simp [lost, M.edge.ne.symm, M.xb.ne.symm, M.ya.ne, M.yb.ne, M.ab.symm])

theorem survives_ay : M.S.survives p M.a y :=
  M.kept M.ya.symm (by
    simp [lost, M.xa.ne.symm, M.ya.ne.symm, M.edge.ne.symm, M.ab])

theorem survives_bx : M.S.survives p M.b x :=
  M.kept M.xb.symm (by
    simp [lost, M.xb.ne.symm, M.yb.ne.symm, M.edge.ne, M.ab.symm])

end Merge

end SimpleGraph.Contacts
