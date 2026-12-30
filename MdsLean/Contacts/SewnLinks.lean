/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SewnFaces

/-!
# Joining two link intervals to form one cycle

At a shared vertex each side contributes a path from the previous to
the next boundary neighbour. From an arbitrary starting neighbour reach
the end of its path, traverse the other path, then finish the first.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}
  {A : Disk T} {B : Disk U} {f : V → Z} {g : W → Z} {i j : V} {u v : W} {s t : Z} {G : SimpleGraph Z} {z : Z}

namespace Disk

variable (A : Disk T) {p : V → Prop}

/-- Starting at a neighbour, reach the forward end without the absent step. -/
theorem exit_link (hi : i ∈ A.rim) (he : T.Adj i j) (hp : p j)
    (hs : ∀ w, T.Adj i w → ¬ A.side i w → p w → p (A.step i w)) : p (A.fw i) := by
  have hh : p (A.fw i) ∨ p (A.fw i) := by
    refine A.around i (fun w => p w ∨ p (A.fw i)) he (A.fw_adj hi) (.inl hp) ?_
    rintro w hw (hg|hg)
    · by_cases hm : A.side i w
      · exact .inr (hm.2 ▸ hg)
      · exact .inl (hs w hw hm hg)
    · exact .inr hg
  exact hh.elim id id

/-- Starting at the backward end, reach every neighbour along the link interval. -/
theorem enter_link (hi : i ∈ A.rim) (he : T.Adj i j) (hp : p (A.bw i))
    (hs : ∀ w, T.Adj i w → ¬ A.side i w → p w → p (A.step i w)) : p j := by
  refine A.around i p (A.bw_adj hi) he hp ?_
  intro w hw h
  by_cases hm : A.side i w
  · rw [hm.2,A.turn hi]
    exact hp
  · exact hs w hw hm h

end Disk

namespace Sewn

variable (H : Sewn A B f g G) {n : Z → Z → Z}
include H

theorem link_from_left (ha : A.fits f n) (hb : B.fits g n) (p : Z → Prop)
    (hj : T.Adj i j) (hz : G.Adj (f i) z)
    (hp : p (f j)) (hs : ∀ w, G.Adj (f i) w → p w → p (n (f i) w)) : p z := by
  have left (w) (hw : T.Adj i w) (hn : ¬ A.side i w) (h : p (f w)) :
      p (f (A.step i w)) := (ha _ _ hw hn) ▸ hs _ (H.edge hw) h
  by_cases hi : i ∈ A.rim
  · obtain ⟨u,hu⟩ := (H.seam.domain i).mp hi
    have hu' := H.seam.on_right hu
    have h1 : p (f (A.fw i)) := A.exit_link (p := fun v => p (f v)) hi hj hp left
    rw [H.seam.turn hu] at h1
    have right (w) (hw : U.Adj u w) (hn : ¬ B.side u w) (h : p (g w)) :
        p (g (B.step u w)) := by
      rw [hu] at hs
      rw [← hb _ _ hw hn]
      exact hs _ (H.swap.edge hw) h
    have all_right {w} (hw : U.Adj u w) : p (g w) :=
      B.enter_link (p := fun v => p (g v)) hu' hw h1 right
    have h2 := all_right (B.fw_adj hu')
    rw [← H.seam.back hu] at h2
    rcases H.adj.mp hz with ⟨a,b,ha',rfl,he⟩|⟨a,b,ha',rfl,he⟩
    · exact A.enter_link (p := fun v => p (f v)) hi (H.seam.left ha' ▸ he) h2 left
    · exact all_right (H.seam.right (ha'.trans hu) ▸ he)
  · rcases H.adj.mp hz with ⟨a,b,ha',rfl,he⟩|⟨a,b,ha',rfl,he⟩
    · exact A.around i (fun v => p (f v)) hj (H.seam.left ha' ▸ he) hp
        (fun w hw => left w hw (fun h => hi h.1))
    · exact (hi (H.seam.on_left ha'.symm)).elim

theorem around (s : Z) (p : Z → Prop) (ht : G.Adj s t) (hz : G.Adj s z) (hp : p t)
    (hs : ∀ w, G.Adj s w → p w → p (H.step s w)) : p z := by
  rcases H.adj.mp ht with ⟨i,j,rfl,rfl,he⟩|⟨u,v,rfl,rfl,he⟩
  · exact H.link_from_left H.fits_left H.fits_right p he hz hp hs
  · exact H.swap.link_from_left H.fits_right H.fits_left p he hz hp hs

omit H in
/-- Gluing the entire rims gives a triangulation of the sphere. -/
def sphere [Fintype Z] (H : Sewn A B f g G) : Sphere G where
  next := H.step
  first := H.first
  second h := (H.face_rule h).1
  face h := (H.face_rule h).2
  around s p := H.around s p
  connected := H.connected
  size := H.size

end Sewn

theorem MatchRims.glue {V W : Type} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {U : SimpleGraph W} {A : Disk T} {B : Disk U} {e : W → V}
    (M : MatchRims A B e) :
    ∃ (Z : Type) (_ : Fintype Z) (G : SimpleGraph Z) (f : V → Z) (g : W → Z),
      Sewn A B f g G :=
  ⟨_,inferInstance,_,_,_,M.seam.paste⟩

end SimpleGraph.Contacts
