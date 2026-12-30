/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.WheelPatch

/-!
# Lemma 3.2. The neighbors of a new wheel

The 13 vertices are the two sides of the bridge, the five rim vertices,
the center, and the five vertices next to the rim edges, in this order.
The last five, with the two bridge vertices on either side, replace
one edge of the surrounding cycle. We check the sets of neighbors of
all 13 vertices in the drawing and then count them.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelPatch

open Puncture
open scoped RimVertices

def added (i : Fin 13) : Nodes := ⟨⟨5 + i.val, by omega⟩, by simp⟩

def rimAt (i : Fin 5) : Nodes := ⟨⟨7 + i.val, by omega⟩, by simp⟩

def panel (i : Fin 5) : Nodes := ⟨⟨13 + i.val, by omega⟩, by simp⟩

def hub : Nodes := added 7

/-- At every new rim vertex the three wheel neighbors and the two
adjacent panels are present. Only rim vertex zero has a bridge. -/
def rimNeighbors (i : Fin 5) : List Nodes :=
  [rimAt (i - 1), hub, rimAt (i + 1), panel (i - 1), panel i] ++
    if i = 0 then [site 3, added 0, added 1] else []

/-- A new cycle vertex sees z, its two cycle neighbors and both ends
of the corresponding edge of the rim. -/
def panelNeighbors (i : Fin 5) : List Nodes :=
  [site 1, if i = 0 then added 0 else panel (i - 1),
    if i = 4 then added 1 else panel (i + 1), rimAt i, rimAt (i + 1)]

/-- The bridge runs from the old rim vertex (site 3) to rimAt 0.
The two vertices on its sides are next to x and y, respectively. -/
def neighbors (i : Fin 13) : List Nodes :=
  (#v[
    [site 1, site 0, panel 0, site 3, rimAt 0],
    [site 1, panel 4, site 2, site 3, rimAt 0],
    rimNeighbors 0, rimNeighbors 1, rimNeighbors 2, rimNeighbors 3, rimNeighbors 4,
    [rimAt 0, rimAt 1, rimAt 2, rimAt 3, rimAt 4],
    panelNeighbors 0, panelNeighbors 1, panelNeighbors 2, panelNeighbors 3, panelNeighbors 4]
      : Vector (List Nodes) 13).get i

theorem interior (i : Fin 13) : added i ∉ patch.rim := by
  rw [mem]
  exact (by decide : ∀ j, (added j).val ∉ rings 0) i

theorem interior_iff (u : Nodes) (hu : u ∉ patch.rim) : ∃ i, added i = u := by
  have pick : ∀ a : Fin 18, a ≠ 0 → a ∉ rings 0 → ∃ j, (added j).val = a := by decide
  obtain ⟨i, hi⟩ := pick _ u.property (mt (mem u).mpr hu)
  exact ⟨i, Subtype.ext hi⟩

/-- Check the mathematical description against all cyclic orders of
the triangulated disk, before taking any degrees. -/
theorem layout (i : Fin 13) : nbr graph (added i) = (neighbors i).toFinset := by
  have pattern : ∀ j, ∀ a : Fin 18, a ∈ rings (added j).val ↔
      a ∈ (neighbors j).map Subtype.val := by decide +kernel
  ext u
  rw [mem_nbr, List.mem_toFinset]
  change u.val ∈ rings (added i).val ↔ _
  rw [pattern, List.mem_map]
  exact ⟨fun ⟨w, hw, h⟩ => Subtype.ext h ▸ hw, fun h => ⟨u, h, rfl⟩⟩

theorem unique (i : Fin 13) : (neighbors i).Nodup :=
  (by decide +kernel : ∀ j, (neighbors j).Nodup) i

theorem count (i : Fin 13) : (neighbors i).length = if i = 2 then 8 else 5 :=
  (by decide : ∀ j, (neighbors j).length = if j = 2 then 8 else 5) i

end WheelPatch

end SimpleGraph.Contacts
