/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Slide

/-!
# Contacts preserved by one step of the cut

The two path vertices have the same label. The exchange of edges
preserves the adjacencies inside every part, the contacts of all other
vertices and the union of the contacts at the two ends of the cut.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T U W : SimpleGraph V} {f : V → C} {x y i j : V}

/-- Contacts seen from at least one of the two arcs. -/
def joint (T : SimpleGraph V) (f : V → C) (x y : V) :=
  foreign T f x ∪ foreign T f y

/-- Edges within parts, the graph away from the split and contacts at
all other vertices are unchanged. -/
structure Transfer (T U : SimpleGraph V) (f : V → C) (x y : V) : Prop where
  inside : WithinEq T U f
  away : ∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → (T.Adj i j ↔ U.Adj i j)
  labels : ∀ i, i ≠ x → i ≠ y → foreign T f i = foreign U f i
  both : joint T f x y = joint U f x y

theorem Transfer.trans (h : Transfer T U f x y) (g : Transfer U W f x y) :
    Transfer T W f x y where
  inside := h.inside.trans g.inside
  away i j hi hj ha hb := (h.away i j hi hj ha hb).trans (g.away i j hi hj ha hb)
  labels i hi hj := (h.labels i hi hj).trans (g.labels i hi hj)
  both := h.both.trans g.both

namespace Slide

variable (D : Slide T f x y) (h : D.Room)
include h

theorem transfer : Transfer T (D.flip h).graph f x y where
  inside := by
    intro i j he
    rw [D.adj h]
    constructor
    · intro ha
      refine .inl ⟨ha,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact D.fa he.symm
      · exact D.fa he
    · rintro (ha|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ha.1
      · exact (h.2 (he.trans D.same.symm)).elim
      · exact (h.2 (he.symm.trans D.same.symm)).elim
  away := by
    intro i j hi hj ha hb
    rw [D.adj h]
    simp [Flip.cut, hi, hj, ha, hb]
  labels := by
    intro i hi hj
    ext c
    rw [mem_foreign, mem_foreign]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨j,he,rfl⟩
      by_cases hg : Flip.cut x D.a i j
      · obtain ⟨rfl,rfl⟩ := hg.resolve_left (fun g => hi g.1)
        exact ⟨y, ((D.right h).mpr (.inl D.ya)).symm, D.same.symm⟩
      · exact ⟨j, (D.flip h).retained he hg, rfl⟩
    · rintro ⟨j,he,rfl⟩
      rcases (D.adj h).mp he with he | ⟨rfl,rfl⟩ | he
      · exact ⟨j,he.1,rfl⟩
      · exact ⟨x,D.xw.symm,D.same⟩
      · exact (hj he.1).elim
  both := by
    ext c
    simp only [joint, mem_union, mem_foreign]
    constructor
    · rintro (⟨hn,i,hi,rfl⟩|⟨hn,i,hi,rfl⟩)
      · by_cases he : i = D.a
        · subst i
          exact .inr ⟨fun e => hn (e.trans D.same.symm), D.a, (D.right h).mpr (.inl D.ya), rfl⟩
        · exact .inl ⟨hn,i,(D.left h).mpr ⟨hi,he⟩,rfl⟩
      · exact .inr ⟨hn,i,(D.right h).mpr (.inl hi),rfl⟩
    · rintro (⟨hn,i,hi,rfl⟩|⟨hn,i,hi,rfl⟩)
      · exact .inl ⟨hn,i,((D.left h).mp hi).1,rfl⟩
      · rcases (D.right h).mp hi with hi | rfl
        · exact .inr ⟨hn,i,hi,rfl⟩
        · exact .inl ⟨h.2,D.w,D.xw,rfl⟩

end Slide

end SimpleGraph.Contacts
