/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RimVertices
import MdsLean.Contacts.RingCode

/-!
# Lemma 3.2. The patch for a wheel with rim length five

Remove the auxiliary vertex 0. The four boundary vertices are 1, 2, 3, 4.
Vertex 2 is z and vertex 4 is on the previous rim. The new bridge is 4–7.
Vertices 5 and 6 lie on its two sides, and 13 through 17 lie along the
five edges of the rim 7, 8, 9, 10, 11 with center 12. The surrounding
cycle now goes from 1 through 5, 13, 14, 15, 16, 17, 6 to 3.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace WheelPatch

open Puncture
open scoped RimVertices

def rings : Fin 18 → List (Fin 18) :=
  (#v[
    [1, 2, 3, 4],
    [0, 4, 5, 2],
    [0, 1, 5, 13, 14, 15, 16, 17, 6, 3],
    [0, 2, 6, 4],
    [0, 3, 6, 7, 5, 1],
    [1, 4, 7, 13, 2],
    [2, 17, 7, 4, 3],
    [4, 6, 17, 11, 12, 8, 13, 5],
    [7, 12, 9, 14, 13],
    [8, 12, 10, 15, 14],
    [9, 12, 11, 16, 15],
    [7, 17, 16, 10, 12],
    [7, 11, 10, 9, 8],
    [2, 5, 7, 8, 14],
    [2, 13, 8, 9, 15],
    [2, 14, 9, 10, 16],
    [2, 15, 10, 11, 17],
    [2, 16, 11, 7, 6]] : Vector (List (Fin 18)) 18).get

theorem valid : RingCode.Valid rings := by decide +kernel

abbrev Nodes := Rest (0 : Fin 18)
abbrev graph := Puncture.graph valid.graph 0

theorem clean : Clean valid.sphere 0 := by
  change ∀ i j, i ∈ rings 0 → j ∈ rings 0 → j ∈ rings i →
    j = RingCode.next rings 0 i ∨ j = RingCode.next rings i 0
  decide +kernel

def patch : Disk graph := Puncture.disk valid.sphere 0 (by rw [Fintype.card_fin]; decide) clean

theorem size : Fintype.card Nodes = 17 := by
  have := Puncture.order (0 : Fin 18)
  rw [Fintype.card_fin] at this
  change Fintype.card (Rest (0 : Fin 18)) = _
  omega

theorem mem (i : Nodes) : i ∈ patch.rim ↔ i.val ∈ rings 0 := Puncture.mem (T := valid.graph) (o := 0) (i := i)

def site (j : Fin 4) : Nodes := ⟨⟨j.val + 1, by omega⟩, by simp⟩

theorem on (j : Fin 4) : site j ∈ patch.rim := by
  rw [mem]
  exact (by decide : ∀ i, (site i).val ∈ rings 0) j

theorem port : Port patch false (fun _ => 0) site where
  inj := by
    intro i j h
    have e := congrArg (fun u : Nodes => u.val.val) h
    change i.val + 1 = j.val + 1 at e
    omega
  boundary i := by
    rw [mem]
    constructor
    · intro hi
      have all : ∀ a : Fin 18, a ∈ rings 0 → ∃ j, (site j).val = a := by decide
      obtain ⟨j, h⟩ := all _ hi
      exact ⟨j, Subtype.ext h⟩
    rintro ⟨j, rfl⟩
    exact (mem (site j)).mp (on j)
  turn j := by
    change fw valid.sphere (site j) = site (j + 1)
    apply Subtype.ext
    rw [val_fw valid.sphere (on j)]
    exact (by decide : ∀ i, RingCode.next rings 0 (site i).val = (site (i + 1)).val) j
  degree _ := Nat.zero_le _

/-- After removing 0 the four boundary degrees are 3, 9, 3 and 5. -/
theorem boundary_degree (j : Fin 4) :
    (nbr graph (site j)).card = (#v[3, 9, 3, 5] : Vector ℕ 4).get j := by
  have h := Puncture.degree valid.graph (site j)
  rw [if_pos (show site j ∈ rim valid.graph 0 from on j), valid.degree] at h
  have val : ∀ i, (rings (site i).val).length = (#v[3, 9, 3, 5] : Vector ℕ 4).get i + 1 := by decide
  exact Nat.add_right_cancel (h.trans (val j))

/-- The edge 14–15 faces z and a new rim vertex, so the construction
can be repeated on the last wheel. -/
def left : Nodes := ⟨14, by decide⟩
def right : Nodes := ⟨15, by decide⟩
def tip : Nodes := ⟨9, by decide⟩

theorem next_edge : graph.Adj left right := by
  change (15 : Fin 18) ∈ rings 14
  decide

theorem off_left : left ∉ patch.rim := by rw [mem]; decide
theorem off_right : right ∉ patch.rim := by rw [mem]; decide

theorem outside_face : patch.step left right = site 1 := by
  have eq : valid.sphere.next left.val right.val = (site 1).val := by
    change RingCode.next rings 14 15 = (site 1).val
    decide
  change Puncture.step valid.sphere left right = _
  rw [Puncture.step, eq, keep_val]

theorem inside_face : patch.step right left = tip := by
  have eq : valid.sphere.next right.val left.val = tip.val := by
    change RingCode.next rings 15 14 = tip.val
    decide
  change Puncture.step valid.sphere right left = _
  rw [Puncture.step, eq, keep_val]

theorem different : site 1 ≠ tip := by decide

theorem separated : ¬ graph.Adj (site 1) tip := by
  change (9 : Fin 18) ∉ rings 2
  decide

end WheelPatch

end SimpleGraph.Contacts
