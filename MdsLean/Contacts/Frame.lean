/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Orbit

/-!
# A distinguished corner of a tetrahedron

At an oriented edge keep a unit weight in one of four positions, corresponding
to its tail, head, left and right corners in a tetrahedron. Moving to the next
neighbour rotates the last three positions. Reversing the edge interchanges
tail and head, and interchanges left and right. Since all degrees are 3 or 6,
the rotation can be followed consistently around every vertex.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

/-- Four indicator weights for one distinguished corner. -/
structure Frame where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  one : a + b + c + d = 1

namespace Frame

def base : Frame := ⟨1, 0, 0, 0, rfl⟩

def rot (s : Frame) : Frame :=
  ⟨s.a, s.c, s.d, s.b, by have := s.one; omega⟩

def flip (s : Frame) : Frame :=
  ⟨s.b, s.a, s.d, s.c, by have := s.one; omega⟩

theorem rot_three (s : Frame) : s.rot.rot.rot = s := rfl
theorem flip_flip (s : Frame) : s.flip.flip = s := rfl

theorem compatible {a b c : Frame} (h1 : b.rot = a.flip) (h2 : c.rot = b.flip) :
    a.rot = c.flip := by
  have hb : b = a.flip.rot.rot := by rw [← h1, rot_three]
  have hc : c = b.flip.rot.rot := by rw [← h2, rot_three]
  rw [hc, hb]
  rfl

end Frame

variable [Fintype V] {T : SimpleGraph V} {s : ℕ} {R : Finset V}

theorem ThreeSix.deg (h : ThreeSix T s) (x : V) :
    (nbr T x).card = 3 ∨ (nbr T x).card = 6 := by
  obtain ⟨A, _, _, h6, h3⟩ := h
  by_cases hx : x ∈ A
  · exact .inr (h6 x hx)
  · exact .inl (h3 x hx)

namespace Sphere

variable (S : Sphere T)

/-- Local frame on a link with a prescribed value at y when y is a neighbour.
At a root choose an arbitrary neighbour to start the same construction. -/
theorem framing (h : ThreeSix T s) (x y : V) (b : Frame) :
    ∃ g : V → Frame, (T.Adj x y → g y = b) ∧
      ∀ z, T.Adj x z → g (S.next x z) = (g z).rot := by
  have hd := h.deg x
  have per : Function.IsPeriodicPt Frame.rot (nbr T x).card b := by
    rcases hd with hd | hd <;> rw [hd] <;> rfl
  by_cases hy : T.Adj x y
  · obtain ⟨g, hg, he⟩ := S.around_state hy Frame.rot b per
    exact ⟨g, fun _ => hg, he⟩
  · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (nbr T x).card by omega)
    obtain ⟨g, _, he⟩ := S.around_state (mem_nbr.mp hz) Frame.rot b per
    exact ⟨g, fun ha => (hy ha).elim, he⟩

/-- Propagate frames away from the root of a spanning tree. -/
def frames (h : ThreeSix T s) (F : Forest T (fun _ => ()) R) (x : V) : V → Frame :=
  if _hx : x ∈ R then (S.framing h x x Frame.base).choose else
    (S.framing h x (F.up x) (frames h F (F.up x) x).flip).choose
termination_by F.ht x
decreasing_by exact (F.step x _hx).2

theorem frames_rot (h : ThreeSix T s) (F : Forest T (fun _ => ()) R)
    {x y : V} (he : T.Adj x y) :
    S.frames h F x (S.next x y) = (S.frames h F x y).rot := by
  rw [frames]
  split
  · exact (S.framing h x x Frame.base).choose_spec.2 y he
  · exact (S.framing h x (F.up x) _).choose_spec.2 y he

theorem frames_parent (h : ThreeSix T s) (F : Forest T (fun _ => ()) R)
    {x : V} (hx : x ∉ R) :
    S.frames h F x (F.up x) = (S.frames h F (F.up x) x).flip := by
  rw [frames, dif_neg hx]
  exact (S.framing h x (F.up x) _).choose_spec.1 (F.step x hx).1

theorem frames_tree (h : ThreeSix T s) (F : Forest T (fun _ => ()) R)
    {x y : V} (he : y ∈ F.near x) :
    S.frames h F y x = (S.frames h F x y).flip := by
  rcases (F.mem_near x y).mp he with ⟨hy, rfl⟩ | ⟨hx, rfl⟩
  · exact S.frames_parent h F hy
  · rw [S.frames_parent h F hx, Frame.flip_flip]

end Sphere

end SimpleGraph.Contacts
