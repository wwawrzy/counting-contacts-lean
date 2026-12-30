/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Tile

/-!
# Oriented triangulated disks with a chordless boundary

A boundary link is temporarily closed by a step from the forward to
the backward neighbour. The missing face at a positive boundary dart
will be provided by the other disk. Opening one triangular face of an
oriented sphere gives the special case used in Section 3.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {i j : V}

/-- A region with one boundary, using the same link convention as Sphere.
The size equation is twice Euler's formula for a triangulated disk. -/
structure Disk (T : SimpleGraph V) where
  rim : Finset V
  nonempty : rim.Nonempty
  fw : V → V
  bw : V → V
  forward : ∀ {i}, i ∈ rim → fw i ∈ rim
  backward : ∀ {i}, i ∈ rim → bw i ∈ rim
  bw_fw : ∀ {i}, i ∈ rim → bw (fw i) = i
  fw_bw : ∀ {i}, i ∈ rim → fw (bw i) = i
  diff : ∀ {i}, i ∈ rim → fw i ≠ bw i
  fw_adj : ∀ {i}, i ∈ rim → T.Adj i (fw i)
  chordless : ∀ {i j}, i ∈ rim → j ∈ rim → T.Adj i j → j = fw i ∨ j = bw i
  step : V → V → V
  turn : ∀ {i}, i ∈ rim → step i (fw i) = bw i
  triangle : ∀ {i j}, T.Adj i j → ¬ (i ∈ rim ∧ j = fw i) →
    T.Adj j (step i j) ∧ step j (step i j) = i ∧ ¬ (j ∈ rim ∧ step i j = fw j)
  around : ∀ (i : V) (p : V → Prop) {j k}, T.Adj i j → T.Adj i k →
    p j → (∀ w, T.Adj i w → p w → p (step i w)) → p k
  connected : T.Preconnected
  size : (∑ i, (nbr T i).card) + 2 * rim.card + 6 = 6 * Fintype.card V

namespace Disk

variable (A : Disk T)

/-- A dart whose left face is absent. -/
def side (i j : V) := i ∈ A.rim ∧ j = A.fw i

theorem bw_adj (hi : i ∈ A.rim) : T.Adj i (A.bw i) := by
  have hh := A.fw_adj (A.backward hi)
  rwa [A.fw_bw hi,adj_comm] at hh

theorem rim_pair (hi : i ∈ A.rim) (hj : j ∈ A.rim) :
    T.Adj i j ↔ j = A.fw i ∨ j = A.bw i :=
  ⟨A.chordless hi hj, by rintro (rfl | rfl); exact A.fw_adj hi; exact A.bw_adj hi⟩

theorem rim_ends (hi : i ∈ A.rim) :
    nbr T i ∩ A.rim = {A.fw i, A.bw i} := by
  ext j
  rw [mem_inter,mem_nbr,mem_insert,mem_singleton]
  refine ⟨fun h => A.chordless hi h.2 h.1, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨A.fw_adj hi,A.forward hi⟩
  · exact ⟨A.bw_adj hi,A.backward hi⟩

end Disk

namespace Tile

variable (A : Tile T)

theorem fw_ne_bw (hi : i ∈ A.corners) : A.fw i ≠ A.bw i := by
  rcases A.mem.mp hi with rfl | rfl | rfl
  · rw [A.fw_x,A.bw_x]; exact A.yz.ne
  · rw [A.fw_y,A.bw_y]; exact A.xz.ne.symm
  · rw [A.fw_z,A.bw_z]; exact A.edge.ne

theorem chordless (hi : i ∈ A.corners) (hj : j ∈ A.corners) (he : T.Adj i j) :
    j = A.fw i ∨ j = A.bw i := by
  rcases A.mem.mp hi with rfl | rfl | rfl <;> rcases A.mem.mp hj with rfl | rfl | rfl <;>
    simp_all

/-- Open a single face, retaining its boundary edges. -/
def disk : Disk T where
  rim := A.corners
  nonempty := ⟨_,A.cx⟩
  fw := A.fw
  bw := A.bw
  forward := A.forward
  backward := A.backward
  bw_fw := A.bw_fw
  fw_bw := A.fw_bw
  diff := A.fw_ne_bw
  fw_adj := A.fw_adj
  chordless := A.chordless
  step := A.S.next
  turn := A.turn
  triangle h hn := ⟨A.S.second h,A.S.face h,mt (A.next_side h).mpr hn⟩
  around := A.S.around
  connected := A.S.connected
  size := by rw [A.card]; exact A.S.size

end Tile

end SimpleGraph.Contacts
