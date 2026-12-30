/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Fan

/-!
# Oriented triangular faces

A face is specified by a dart and its successor. We use the three directed
sides, so the two faces of the same triangle on three vertices are kept
distinct.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {i j : V}

/-- One chosen oriented face, rooted at the dart x to y. -/
structure Tile (T : SimpleGraph V) where
  S : Sphere T
  x : V
  y : V
  edge : T.Adj x y

namespace Tile

variable (A : Tile T)

def z := A.S.next A.x A.y

theorem xz : T.Adj A.x A.z := A.S.first A.edge
theorem yz : T.Adj A.y A.z := A.S.second A.edge

def corners : Finset V := {A.x, A.y, A.z}

theorem mem : i ∈ A.corners ↔ i = A.x ∨ i = A.y ∨ i = A.z := by simp [corners]

theorem cx : A.x ∈ A.corners := A.mem.mpr (.inl rfl)
theorem cy : A.y ∈ A.corners := A.mem.mpr (.inr (.inl rfl))
theorem cz : A.z ∈ A.corners := A.mem.mpr (.inr (.inr rfl))

theorem card : A.corners.card = 3 := by
  simp [corners, card_insert_of_notMem, A.edge.ne, A.xz.ne, A.yz.ne]

def fw (i : V) := if i = A.x then A.y else if i = A.y then A.z else A.x

def bw (i : V) := if i = A.x then A.z else if i = A.y then A.x else A.y

@[simp] theorem fw_x : A.fw A.x = A.y := by simp [fw]
@[simp] theorem fw_y : A.fw A.y = A.z := by simp [fw, A.edge.ne.symm]
@[simp] theorem fw_z : A.fw A.z = A.x := by simp [fw, A.xz.ne.symm, A.yz.ne.symm]
@[simp] theorem bw_x : A.bw A.x = A.z := by simp [bw]
@[simp] theorem bw_y : A.bw A.y = A.x := by simp [bw, A.edge.ne.symm]
@[simp] theorem bw_z : A.bw A.z = A.y := by simp [bw, A.xz.ne.symm, A.yz.ne.symm]

theorem forward (hi : i ∈ A.corners) : A.fw i ∈ A.corners := by
  rcases A.mem.mp hi with rfl | rfl | rfl <;> simp [A.cx, A.cy, A.cz]

theorem backward (hi : i ∈ A.corners) : A.bw i ∈ A.corners := by
  rcases A.mem.mp hi with rfl | rfl | rfl <;> simp [A.cx, A.cy, A.cz]

theorem bw_fw (hi : i ∈ A.corners) : A.bw (A.fw i) = i := by
  rcases A.mem.mp hi with rfl | rfl | rfl <;> simp

theorem fw_bw (hi : i ∈ A.corners) : A.fw (A.bw i) = i := by
  rcases A.mem.mp hi with rfl | rfl | rfl <;> simp

theorem fw_fw (hi : i ∈ A.corners) : A.fw (A.fw i) = A.bw i := by
  rcases A.mem.mp hi with rfl | rfl | rfl <;> simp

theorem fw_adj (hi : i ∈ A.corners) : T.Adj i (A.fw i) := by
  rcases A.mem.mp hi with rfl | rfl | rfl
  · rw [fw_x]; exact A.edge
  · rw [fw_y]; exact A.yz
  · rw [fw_z]; exact A.xz.symm

theorem turn (hi : i ∈ A.corners) : A.S.next i (A.fw i) = A.bw i := by
  rcases A.mem.mp hi with rfl | rfl | rfl
  · rw [fw_x, bw_x]; rfl
  · rw [fw_y, bw_y]; exact A.S.face A.edge
  · rw [fw_z, bw_z]; exact A.S.back A.edge

/-- Positive boundary steps. -/
def side (i j : V) := i ∈ A.corners ∧ j = A.fw i

theorem next_side (he : T.Adj i j) :
    A.side i j ↔ A.side j (A.S.next i j) := by
  have move {u v} (h : A.side u v) : A.side v (A.S.next u v) := by
    rcases h with ⟨hu, rfl⟩
    exact ⟨A.forward hu, (A.turn hu).trans (A.fw_fw hu).symm⟩
  refine ⟨move, fun h => ?_⟩
  have h' := move (move h)
  rwa [A.S.face he, A.S.back he] at h'

theorem orbit (p : V → Prop) (hi : i ∈ A.corners) (hj : j ∈ A.corners)
    (hp : p i) (hs : ∀ w ∈ A.corners, p w → p (A.fw w)) : p j := by
  have hp' := hs i hi hp
  have hp'' := hs _ (A.forward hi) hp'
  rcases A.mem.mp hi with rfl | rfl | rfl <;> rcases A.mem.mp hj with rfl | rfl | rfl <;>
    simp only [fw_x, fw_y, fw_z] at * <;> assumption

end Tile

end SimpleGraph.Contacts
