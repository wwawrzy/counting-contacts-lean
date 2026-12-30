/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.RimMatch
import MdsLean.Contacts.RimOpening

/-!
# The outer cycle in Lemma 3.2

An open drawing is the disk obtained by omitting the auxiliary
exterior vertex z from its rotation system. Its vertices are the
remaining vertices and its boundary is the link of z. Only at the
last step do we use the edges from the boundary to z.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelChain

open Puncture
open scoped RimVertices

variable {V : Type} [Fintype V] {G : SimpleGraph V} {z : V} {S : Sphere G}

/-- Degrees in the open drawing, before joining z to the outer cycle. -/
def before (G : SimpleGraph V) (z i : V) : ℕ := ((nbr G i).erase z).card

theorem before_eq (G : SimpleGraph V) (z : V) (i : Rest z) :
    before G z i.val = (nbr (Puncture.graph G z) i).card := by
  rw [before, ← neighbours, card_image_of_injective _ Subtype.val_injective]

theorem on_cycle {i : V} (h : G.Adj z i) :
    before G z i + 1 = (nbr G i).card :=
  card_erase_add_one (mem_nbr.mpr h.symm)

theorem inside {i : V} (h : ¬ G.Adj z i) :
    before G z i = (nbr G i).card := by
  rw [before, erase_eq_of_notMem (fun m => h (mem_nbr.mp m).symm)]

/-- The edge ij of the outer cycle has a third vertex off that cycle
in the inner face. The face on its other side is omitted from the disk. -/
theorem inner_face (clean : Clean S z) (large : 4 ≤ (nbr G z).card) {i j : V}
    (hi : G.Adj z i) (hj : G.Adj z j) (edge : G.Adj i j)
    (inner : S.next i j ≠ z) : ¬ G.Adj z (S.next i j) := by
  rcases clean i j hi hj edge with h | h
  · rw [h] at inner
    exact (inner (S.face hi)).elim
  have back : S.next z j = i := by rw [h, S.face hi.symm]
  have outside := S.beyond_rim clean large hj
  rw [Sphere.oppositeRim, back] at outside
  exact outside

/-- The invariant for the next join. The only possible exception to
the residue condition is on the outside of this disk. -/
structure OuterCycle (S : Sphere G) (z : V) : Prop where
  length : 5 ≤ (nbr G z).card
  simple : Clean S z
  face : ∀ i j, G.Adj z i → G.Adj z j → G.Adj i j →
    S.next i j ≠ z → ¬ G.Adj z (S.next i j)
  four : ∀ i, G.Adj z i → before G z i = 4
  interior : ∀ i, i ≠ z → ¬ G.Adj z i → before G z i % 3 = 2

namespace OuterCycle

/-- The open drawing is triangulated inside its one boundary cycle. -/
def disk (H : OuterCycle S z) : Disk (Puncture.graph G z) :=
  Puncture.disk S z (by have := H.length.trans (card_le_univ (nbr G z)); omega) H.simple

/-- The underlying graph of the drawing has exactly these boundary degrees. -/
theorem four_in_disk (H : OuterCycle S z) (i : Rest z) (hi : i ∈ H.disk.rim) :
    (nbr (Puncture.graph G z) i).card = 4 :=
  (before_eq G z i).symm.trans (H.four i.val (Puncture.mem.mp hi))

/-- Closing the disk adds one neighbor to each boundary vertex.
It adds none to any other vertex. -/
theorem close (H : OuterCycle S z) (i : V) (hi : i ≠ z) :
    (nbr G i).card % 3 = 2 := by
  by_cases on : G.Adj z i
  · have four := H.four_in_disk ⟨i, hi⟩ (Puncture.mem.mpr on)
    rw [← before_eq] at four
    rw [← on_cycle on, show before G z i = 4 from four]
  rw [← inside on]
  exact H.interior i hi on

end OuterCycle

end WheelChain

end SimpleGraph.Contacts
