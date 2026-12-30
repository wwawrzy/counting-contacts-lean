/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.CapJoin
import MdsLean.Contacts.OtherPole

/-!
# Transporting the unused pole through a seam

The second centre and its neighbours are disjoint from the seam.
Their neighbourhoods and incident face orders agree with the old
ones under the inclusion. All counted vertices avoid the next cone.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z M : Type} [Fintype W] [Fintype Z] [Fintype M]
  {G : SimpleGraph W} {H : SimpleGraph Z} {U : SimpleGraph M}
  {A : Disk G} {B : Disk H} {f : W → M} {g : Z → M}
  {m : ℕ} [NeZero m] {P Q : Fin m → ℕ} {x : Fin m → W} {y : Fin m → Z}
  {X : Finset W} {Y : Finset Z} {r a b w h : ℕ} {rev : Bool}

/-- The centre and all its neighbours avoid the gluing boundary. -/
def FarCone (A : Disk G) (o : W) := o ∉ A.rim ∧ ∀ i, G.Adj o i → i ∉ A.rim

namespace Sewn

variable {v : Z} (J : Sewn A B f g U) (E : FarCone B v)
include J E

theorem cone_neighbours {s : M} (h : U.Adj (g v) s) : ∃ i, H.Adj v i ∧ g i = s := by
  have hh := mem_nbr.mpr h
  rw [J.swap.off E.1] at hh
  obtain ⟨i,hi,he⟩ := mem_image.mp hh
  exact ⟨i,mem_nbr.mp hi,he⟩

theorem cone_forward {i : Z} (hi : H.Adj v i) :
    J.sphere.next (g v) (g i) = g (B.step v i) :=
  J.fits_right _ _ hi (fun h => E.1 h.1)

theorem cone_backward {i : Z} (hi : H.Adj v i) :
    J.sphere.next (g i) (g v) = g (B.step i v) :=
  J.fits_right _ _ hi.symm (fun h => E.2 _ hi h.1)

theorem keep_pole (R : Pole H B.step rev P v y) :
    Pole U J.sphere.next rev P (g v) (g ∘ y) where
  inj := J.seam.right.comp R.inj
  boundary := by
    intro s
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := J.cone_neighbours E he
      obtain ⟨j,rfl⟩ := (R.boundary i).mp hi
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact J.swap.edge (R.edge j)
  turn := by
    intro j
    have hh := R.turn j
    simp only [Function.comp_apply,J.cone_backward E (R.edge j),J.cone_forward E (R.edge j)]
    split
    · next hr => rw [if_pos hr] at hh; rw [hh]
    · next hr => rw [if_neg hr] at hh; rw [hh]
  clean := by
    intro s t hs ht he
    obtain ⟨i,hi,rfl⟩ := J.cone_neighbours E hs
    obtain ⟨j,hj,rfl⟩ := J.cone_neighbours E ht
    rw [J.cone_forward E hi,J.cone_backward E hi]
    exact (R.clean _ _ hi hj (J.swap.induced.mp he)).imp (congrArg g) (congrArg g)
  degree := by
    intro j
    rw [Function.comp_apply,J.swap.off_degree (E.2 _ (R.edge j))]
    exact R.degree j

theorem remote (hY : Remote H v Y) : Remote U (g v) (contributors A f g X Y) := by
  intro s hs
  rcases mem_union.mp hs with hl|hr
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    refine ⟨fun h => E.1 (J.seam.on_right h),fun h => ?_⟩
    obtain ⟨j,hj,he⟩ := J.cone_neighbours E h
    exact E.2 j hj (J.seam.on_right he.symm)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact ⟨J.seam.right.ne (hY j hj).1,fun h => (hY j hj).2 (J.swap.induced.mp h)⟩

end Sewn

/-- At the next gluing, use the indexing direction required on the left. -/
theorem Pole.orient {S : Sphere G} {o : W} (D : Pole G S.next rev P o x) :
    ∃ S' : Sphere G, Pole G S'.next true P o x := by
  cases rev
  · exact ⟨S.reflect,D.inj,D.boundary,D.turn,
      fun i j hi hj he => (D.clean i j hi hj he).symm,D.degree⟩
  · exact ⟨S,D⟩

end SimpleGraph.Contacts
