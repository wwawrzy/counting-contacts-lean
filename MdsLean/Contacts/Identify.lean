/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Seam

/-!
# A vertex set for gluing two disks

Keep every vertex of the first disk and adjoin just the non-boundary
vertices of the second disk. This construction also permits specifying
the matching by a common set of indices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}
  {A : Disk T} {B : Disk U} {f : V → Z} {g : W → Z} {i j : V} {u v : W} {s t : Z}

/-- Match the second rim to the first in reverse cyclic order. -/
structure MatchRims (A : Disk T) (B : Disk U) (e : W → V) : Prop where
  maps : ∀ u ∈ B.rim, e u ∈ A.rim
  inj : ∀ u ∈ B.rim, ∀ v ∈ B.rim, e u = e v → u = v
  onto : ∀ i ∈ A.rim, ∃ u ∈ B.rim, e u = i
  turn : ∀ u ∈ B.rim, e (B.fw u) = A.bw (e u)

namespace MatchRims

variable {e : W → V} (M : MatchRims A B e)

/-- Add only vertices off the shared rim. -/
abbrev Joined (V : Type*) (B : Disk U) := V ⊕ {u // u ∉ B.rim}

def enter (B : Disk U) (e : W → V) (u : W) : Joined V B :=
  if h : u ∈ B.rim then .inl (e u) else .inr ⟨u,h⟩

omit [Fintype V] in
theorem coincide : (Sum.inl i : Joined V B) = enter B e u ↔ u ∈ B.rim ∧ i = e u := by
  by_cases hu : u ∈ B.rim <;> simp [enter,hu]

include M

theorem back (hu : u ∈ B.rim) : e (B.bw u) = A.fw (e u) := by
  have hh := M.turn _ (B.backward hu)
  rw [B.fw_bw hu] at hh
  exact (A.fw_bw (M.maps _ (B.backward hu))).symm.trans (congrArg A.fw hh.symm)

theorem injective : Function.Injective (enter B e) := by
  intro u v h
  by_cases hu : u ∈ B.rim <;> by_cases hv : v ∈ B.rim <;> simp [enter,hu,hv] at h
  · exact M.inj u hu v hv h
  · exact h

theorem seam : Seam A B Sum.inl (enter B e) where
  left := Sum.inl_injective
  right := M.injective
  cover := by
    rintro (i | ⟨u,hu⟩)
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨u,by simp [enter,hu]⟩
  domain := by
    intro i
    constructor
    · intro hi
      obtain ⟨u,hu,rfl⟩ := M.onto i hi
      exact ⟨u,coincide.mpr ⟨hu,rfl⟩⟩
    · rintro ⟨u,h⟩
      obtain ⟨hu,rfl⟩ := coincide.mp h
      exact M.maps _ hu
  range := by
    intro u
    exact ⟨fun h => ⟨e u,(coincide.mpr ⟨h,rfl⟩).symm⟩,
      by rintro ⟨i,h⟩; exact (coincide.mp h.symm).1⟩
  turn := by
    intro i u h
    obtain ⟨hu,rfl⟩ := coincide.mp h
    exact coincide.mpr ⟨B.backward hu,(M.back hu).symm⟩
  back := by
    intro i u h
    obtain ⟨hu,rfl⟩ := coincide.mp h
    exact coincide.mpr ⟨B.forward hu,(M.turn _ hu).symm⟩

end MatchRims

namespace Tile

variable (L : Tile T) (R : Tile U)

/-- Correspondence x ↔ x, y ↔ z, z ↔ y. -/
def identify (u : W) := if u = R.x then L.x else if u = R.y then L.z else L.y

@[simp] theorem identify_x : L.identify R R.x = L.x := by simp [identify]
@[simp] theorem identify_y : L.identify R R.y = L.z := by simp [identify,R.edge.ne.symm]
@[simp] theorem identify_z : L.identify R R.z = L.y := by
  simp [identify,R.xz.ne.symm,R.yz.ne.symm]

theorem unidentify (hu : u ∈ R.corners) : R.identify L (L.identify R u) = u := by
  rcases R.mem.mp hu with rfl|rfl|rfl <;> simp

theorem match_faces : MatchRims L.disk R.disk (L.identify R) where
  maps := by
    intro u hu
    rcases R.mem.mp hu with rfl | rfl | rfl <;> simp only [identify_x,identify_y,identify_z]
    · exact L.cx
    · exact L.cz
    · exact L.cy
  inj := by
    intro u hu v hv he
    exact (L.unidentify R hu).symm.trans ((congrArg (R.identify L) he).trans (L.unidentify R hv))
  onto := by
    intro i hi
    rcases L.mem.mp hi with rfl | rfl | rfl
    · exact ⟨_,R.cx,L.identify_x R⟩
    · exact ⟨_,R.cz,L.identify_z R⟩
    · exact ⟨_,R.cy,L.identify_y R⟩
  turn := by
    intro u hu
    change L.identify R (R.fw u) = L.bw (L.identify R u)
    rcases R.mem.mp hu with rfl | rfl | rfl <;> simp

end Tile

end SimpleGraph.Contacts
