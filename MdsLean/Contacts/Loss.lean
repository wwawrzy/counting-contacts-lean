/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Diagonals

/-!
# Lemma 3.5. Which incidences are lost?

At a starting corner the new diagonal replaces the deleted neighbor. At
the other corner charge the lost neighbor to the incoming edge in the
vertex's own part. The face on the right of that edge is unique.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*} [Fintype V] {T : SimpleGraph V} {f : V → C} {X : Finset V}
  {x y : V}

namespace FourFaces

variable (E : FourFaces T f X)

theorem end_own (hq : y ∈ quads T X) (he : T.Adj x y) (hn : ¬ E.Start x y) :
    E.S.next x y ∈ own T f X x := by
  have hh := (E.previous hq he.symm).mp (fun h => hn ⟨hq, h⟩)
  have heq := (mem_filter.mp hh).2
  rw [E.S.face he] at heq
  exact mem_own.mpr ⟨⟨E.link_in_X (mem_quads.mp hq).1 (E.S.second he), E.S.first he⟩, heq⟩

/-- These faces have no new diagonal incident with x. -/
def losses (x : V) : Finset V :=
  (quads T X).filter fun y => T.Adj x y ∧ ¬ E.Start x y

/-- Two losses cannot be charged to the same neighbor in the part of x. -/
theorem lost_le (x : V) : (E.losses x).card ≤ (own T f X x).card := by
  refine card_le_card_of_injOn (E.S.next x) ?_ ?_
  · intro y hy
    obtain ⟨hq, he, hn⟩ := mem_filter.mp hy
    exact E.end_own hq he hn
  intro y hy z hz
  exact E.S.next_inj (mem_filter.mp hy).2.1 (mem_filter.mp hz).2.1

/-- The diagonal at a starting corner replaces exactly one deleted neighbor.
Different faces give different new edges. -/
theorem replaced (x : V) :
    (nbr E.diagonals x).card + (E.losses x).card = (withinSet T (quads T X) x).card := by
  let R := withinSet T (quads T X) x
  have lost : E.losses x = R.filter fun y => ¬ E.Start x y := by
    ext y
    simp [losses, R, and_assoc]
  rw [lost, ← card_filter_add_card_filter_not (s := withinSet T (quads T X) x) (E.Start x)]
  congr 1
  symm
  refine card_bij (fun y _ => E.S.opp y x) ?_ ?_ ?_
  · exact fun y h => mem_nbr.mpr ⟨y, (mem_filter.mp h).2, rfl⟩
  · exact fun _ h _ h' => E.distinct_diagonals (mem_filter.mp h).2 (mem_filter.mp h').2
  · intro z hz
    obtain ⟨y, h, rfl⟩ := mem_nbr.mp hz
    exact ⟨y, mem_filter.mpr ⟨mem_within.mpr ⟨h.1, (E.start_adj h).symm⟩, h⟩, rfl⟩

end FourFaces

end SimpleGraph.Contacts
