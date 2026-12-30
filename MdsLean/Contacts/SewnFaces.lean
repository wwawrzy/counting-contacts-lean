/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RimSum

/-!
# Oriented faces on both sides of the seam

An interior dart belongs to just one disk. A shared dart has exactly
one surviving incident face in its direction, since the two rims are
identified in reverse order. Thus every dart has a unique successor.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}
  {A : Disk T} {B : Disk U} {f : V → Z} {g : W → Z} {i j : V} {u v : W} {s t : Z} {G : SimpleGraph Z} {z : Z}

/-- An oriented triangle retained on the indicated side. -/
def Disk.carries (A : Disk T) (f : V → Z) (s t z : Z) :=
  ∃ i j, f i = s ∧ f j = t ∧ T.Adj i j ∧ ¬ A.side i j ∧ f (A.step i j) = z

/-- Agreement with every retained face of the disk. -/
def Disk.fits (A : Disk T) (f : V → Z) (n : Z → Z → Z) :=
  ∀ i j, T.Adj i j → ¬ A.side i j → n (f i) (f j) = f (A.step i j)

namespace Sewn

variable (H : Sewn A B f g G)
include H

theorem from_left (he : T.Adj i j) :
    ∃ z, A.carries f (f i) (f j) z ∨ B.carries g (f i) (f j) z := by
  by_cases hs : A.side i j
  · obtain ⟨u,hu⟩ := (H.seam.domain i).mp hs.1
    have hj : f j = g (B.bw u) := (congrArg f hs.2).trans (H.seam.turn hu)
    obtain ⟨hh,ht⟩ := H.seam.opposite hu hj he
    exact ⟨_,.inr ⟨u,_,hu.symm,hj.symm,hh,ht.mp hs,rfl⟩⟩
  · exact ⟨_,.inl ⟨i,j,rfl,rfl,he,hs,rfl⟩⟩

theorem exists_face (he : G.Adj s t) : ∃ z, A.carries f s t z ∨ B.carries g s t z := by
  rcases H.adj.mp he with ⟨i,j,rfl,rfl,h⟩|⟨u,v,rfl,rfl,h⟩
  · exact H.from_left h
  · obtain ⟨z,hz⟩ := H.swap.from_left h
    exact ⟨z,hz.symm⟩

theorem one_face (he : T.Adj i j) (hn : ¬ A.side i j)
    (hz : A.carries f (f i) (f j) z ∨ B.carries g (f i) (f j) z) :
    z = f (A.step i j) := by
  rcases hz with ⟨a,b,ha,hb,_,_,rfl⟩|⟨u,v,hu,hv,_,hs,_⟩
  · rw [H.seam.left ha,H.seam.left hb]
  · exact (hn ((H.seam.opposite hu.symm hv.symm he).2.mpr hs)).elim

omit H in
/-- Choose the third vertex of the surviving face. -/
def step (H : Sewn A B f g G) (s t : Z) : Z :=
  if he : G.Adj s t then (H.exists_face he).choose else s

theorem step_spec (he : G.Adj s t) :
    A.carries f s t (H.step s t) ∨ B.carries g s t (H.step s t) := by
  rw [step,dif_pos he]
  exact (H.exists_face he).choose_spec

theorem fits_left : A.fits f H.step :=
  fun _ _ he hn => H.one_face he hn (H.step_spec (H.edge he))

theorem fits_right : B.fits g H.step :=
  fun _ _ he hn => H.swap.one_face he hn (H.step_spec (H.swap.edge he)).symm

theorem triangle {n : Z → Z → Z} (hn : A.fits f n)
    (hz : A.carries f s t z) : G.Adj t z ∧ n t z = s := by
  obtain ⟨i,j,rfl,rfl,he,hs,rfl⟩ := hz
  obtain ⟨hh,ht,hu⟩ := A.triangle he hs
  exact ⟨H.edge hh,(hn _ _ hh hu).trans (congrArg f ht)⟩

theorem face_rule (he : G.Adj s t) :
    G.Adj t (H.step s t) ∧ H.step t (H.step s t) = s := by
  rcases H.step_spec he with h|h
  · exact H.triangle H.fits_left h
  · exact H.swap.triangle H.fits_right h

theorem first (he : G.Adj s t) : G.Adj s (H.step s t) := by
  obtain ⟨ha,hb⟩ := H.face_rule he
  have hh := (H.face_rule ha).1
  rwa [hb,adj_comm] at hh

end Sewn

end SimpleGraph.Contacts
