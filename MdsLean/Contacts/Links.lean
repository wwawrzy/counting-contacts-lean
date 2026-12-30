/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Solid
import MdsLean.Contacts.Estimates

/-!
# Consecutive neighbors

The two faces at an edge of a triangulation with at least four vertices
have different third vertices. Record the starts of those pairs of
consecutive neighbors that lie in the same part.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {x y : V}

namespace Sphere

variable (S : Sphere T)

/-- Pairs of consecutive neighbours in the same part. -/
def equalPairs (f : V → C) (x : V) : Finset V :=
  (nbr T x).filter fun y => f y = f (S.next x y)

/-- Two consecutive steps cannot return to the start in a nondegenerate link. -/
theorem next_next_ne (hn : 4 ≤ Fintype.card V) (he : T.Adj x y) :
    S.next x (S.next x y) ≠ y :=
  fun h => S.distinct hn he (S.next_inj (S.first he) (S.second he.symm)
    (h.trans (S.face he.symm).symm))

theorem three_neighbours (hn : 4 ≤ Fintype.card V) (he : T.Adj x y) :
    ({y, S.next x y, S.next y x} : Finset V) ⊆ nbr T x ∧
    ({y, S.next x y, S.next y x} : Finset V).card = 3 := by
  constructor
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_nbr.mpr he
    · exact mem_nbr.mpr (S.first he)
    · exact mem_nbr.mpr (S.second he.symm)
  · rw [card_insert_of_notMem, card_pair (S.distinct hn he)]
    simp [(S.second he).ne, (S.first he.symm).ne]

end Sphere

end SimpleGraph.Contacts
