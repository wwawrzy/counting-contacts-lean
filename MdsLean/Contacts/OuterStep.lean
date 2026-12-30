/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.JoinCycles

/-!
# Degrees and faces after joining two outer cycles

For boundary vertices the loss of one neighbor is compensated by
one new neighbor. Only the two third vertices gain three neighbors.
Consequently the new disk satisfies the hypotheses for another join.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelChain

open Puncture
open scoped RimVertices

variable {V M : Type} [Fintype V] [Fintype M] {G : SimpleGraph V} {U : SimpleGraph M}
  {u v : V} {B : Bisect G u v} {l : V → M} {r : Fin 11 → M} {p s t : M}

namespace JoinCycles

variable (H : JoinCycles B U l r p s t)
include H

/-- At each end of a removed edge the missing neighbor is replaced
by the new vertex on the same side of the drawing. -/
theorem ends :
    ¬ U.Adj (l u) (l v) ∧ ¬ U.Adj (r 6) (r 7) ∧
    U.Adj p (l u) ∧ U.Adj p (r 7) ∧ U.Adj s (l v) ∧ U.Adj s (r 6) := by
  have E := H.edges
  have upper : {l u, r 7, l B.b, r 1} ⊆ nbr U p := E.top ▸ erase_subset (l B.a) (nbr U p)
  have lower : {l v, r 6, l B.b, r 1} ⊆ nbr U s := E.bottom ▸ erase_subset (l B.a) (nbr U s)
  refine ⟨fun h => (E.left u v |>.mp h).2 (.inl ⟨rfl, rfl⟩),
    fun h => (E.right 6 7 |>.mp h).2 (.inl ⟨rfl, rfl⟩), ?_⟩
  exact ⟨mem_nbr.mp (upper (by simp)), mem_nbr.mp (upper (by simp)),
    mem_nbr.mp (lower (by simp)), mem_nbr.mp (lower (by simp))⟩

/-- The two third vertices gain one another and the upper and lower
new vertices. No other old vertex gains in degree. -/
theorem gains :
    U.Adj (l B.b) (r 1) ∧ U.Adj p (l B.b) ∧ U.Adj p (r 1) ∧
    U.Adj s (l B.b) ∧ U.Adj s (r 1) ∧
    before U t (l B.b) = before G B.a B.b + 3 ∧
    before U t (r 1) = before Layers.valid12.graph 11 (1 : Fin 11).castSucc + 3 := by
  have E := H.edges
  have upper : {l u, r 7, l B.b, r 1} ⊆ nbr U p := E.top ▸ erase_subset (l B.a) (nbr U p)
  have lower : {l v, r 6, l B.b, r 1} ⊆ nbr U s := E.bottom ▸ erase_subset (l B.a) (nbr U s)
  refine ⟨(E.bridge B.b B.ab.symm 1).mpr ⟨rfl, rfl⟩,
    mem_nbr.mp (upper (by simp)), mem_nbr.mp (upper (by simp)),
    mem_nbr.mp (lower (by simp)), mem_nbr.mp (lower (by simp)), ?_, ?_⟩
  · rw [H.old _ B.ab.symm, if_pos rfl]
  rw [H.small, if_pos rfl]

/-- Every vertex of the new outer cycle has degree four. -/
theorem boundary_four (i : M) (hi : U.Adj t i) : before U t i = 4 := by
  rcases H.edges.cover i with ⟨a, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
  · have on := (H.retained a).mp hi
    have ne : a ≠ B.b := fun e => H.dashed.2.1 (e ▸ on)
    rw [H.old _ on.ne.symm, if_neg ne, H.first.four a on]
  · have on := (H.inserted j).mp hi
    rw [H.small, SmallWheel.degrees, if_pos on, if_neg (by omega : j ≠ 1)]
  · exact H.new.1
  exact H.new.2

/-- Interior degrees are unchanged or increase by three. -/
theorem interior_two (i : M) (hi : i ≠ t) (off : ¬ U.Adj t i) :
    before U t i % 3 = 2 := by
  rcases H.edges.cover i with ⟨a, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
  · have ne : a ≠ B.a := fun e => hi ((congrArg l e).trans H.cap.symm)
    have h := H.first.interior a ne (mt (H.retained a).mpr off)
    by_cases third : a = B.b
    · subst a
      rw [H.gains.2.2.2.2.2.1]
      omega
    rw [H.old a ne, if_neg third, add_zero, h]
  · have small := mt (H.inserted j).mpr off
    by_cases third : j = 1
    · subst j
      rw [H.gains.2.2.2.2.2.2, SmallWheel.degrees, if_neg small]
    rw [H.small, SmallWheel.degrees, if_neg small, if_neg third]
  · exact (off H.onCycle.1).elim
  exact (off H.onCycle.2).elim

/-- Interior faces are triangles because the open graph is a
triangulated disk. The outer cycle has no chords. Thus a triangle
touching its edge has its third vertex in the interior. -/
theorem again {S : Sphere U} (clean : Clean S t) : OuterCycle S t := by
  have length := H.length
  have large := H.first.length
  have face := @inner_face M _ U t S clean (by omega)
  exact ⟨by omega, clean, fun _ _ => face, H.boundary_four, H.interior_two⟩

end JoinCycles

end WheelChain

end SimpleGraph.Contacts
