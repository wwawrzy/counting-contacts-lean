/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RimOpening
import MdsLean.Contacts.WheelPattern
import MdsLean.Contacts.RimMatch

/-!
# Lemma 3.2 for r = 5. Opening one edge of the outer cycle

Remove the chosen edge of the first cycle. The two new vertices
and the wheel with five rim vertices fit in the resulting opening.
The rotation system includes an auxiliary exterior vertex. The
open drawing and the precise effect on both cycles are in JoinCycles.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

open scoped RimVertices
open Puncture

/-- Only the exterior vertex is allowed to have a different residue. The
distinguished cycle edge has this vertex and a rim vertex on its two sides. -/
def WheelChain (N d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V) (B : Bisect G x y),
    ¬ G.Adj B.a B.b ∧ Fintype.card V = N ∧ (nbr G B.a).card = d ∧
    ∀ i, i ≠ B.a → (nbr G i).card % 3 = 2

namespace WheelChain

namespace Attachment

variable {V M : Type} [Fintype V] [Fintype M] {G : SimpleGraph V} {U : SimpleGraph M}
  {x y : V} {B : Bisect G x y} {no : ¬ G.Adj B.a B.b}
  {f : Rest (none : Option V) → M} {g : WheelPatch.Nodes → M}
  (J : Sewn (B.opening no) WheelPatch.patch f g U)
  (matchUp : ∀ i, f (B.boundary i) = g (WheelPatch.site i))

include J matchUp in
/-- The two old cycle vertices keep their degrees. The old rim vertex
gains three neighbors, and z gains seven. -/
theorem old_degree (i : V) :
    (nbr U (f (Bisect.kept i))).card = (nbr G i).card +
      if i = B.a then 7 else if i = B.b then 3 else 0 := by
  have openDeg := B.opening_degree i
  by_cases on : i ∈ B.quad
  · have join (j : Fin 4) :
        (nbr U (f (B.boundary j))).card + 2 =
        (nbr (Puncture.graph B.graph none) (B.boundary j)).card +
          (#v[3, 9, 3, 5] : Vector ℕ 4).get j := by
      exact (J.on_degree (matchUp j)).trans
        (congrArg (_ + ·) (WheelPatch.boundary_degree j))
    rcases B.mem.mp on with hx | hy | ha | hb <;> subst i
    · have h := join 0
      change (nbr U (f (Bisect.kept x))).card + 2 =
        (nbr (Puncture.graph B.graph none) (Bisect.kept x)).card + 3 at h
      simp only [B.xa.ne, B.xb.ne, if_false, true_or, if_true] at openDeg ⊢
      omega
    · have h := join 2
      change (nbr U (f (Bisect.kept y))).card + 2 =
        (nbr (Puncture.graph B.graph none) (Bisect.kept y)).card + 3 at h
      simp only [B.ya.ne, B.yb.ne, if_false, or_true, if_true] at openDeg ⊢
      omega
    · have h := join 1
      change (nbr U (f (Bisect.kept B.a))).card + 2 =
        (nbr (Puncture.graph B.graph none) (Bisect.kept B.a)).card + 9 at h
      simp only [B.xa.ne.symm, B.ya.ne.symm, or_self, if_false, if_true] at openDeg ⊢
      omega
    have h := join 3
    change (nbr U (f (Bisect.kept B.b))).card + 2 =
      (nbr (Puncture.graph B.graph none) (Bisect.kept B.b)).card + 5 at h
    simp only [B.xb.ne.symm, B.yb.ne.symm, B.ab.symm, or_self, if_false, if_true] at openDeg ⊢
    omega
  rw [J.off_degree (mt (B.boundary_mem no i).mp on)]
  rw [B.mem] at on
  split_ifs at openDeg ⊢ <;> grind

open WheelPatch

/-- After gluing we can again open a place at the final wheel. -/
def nextEdge : Bisect U (g left) (g right) where
  S := J.sphere
  edge := J.swap.edge next_edge
  diff := by
    have front := J.fits_right _ _ next_edge (fun h => off_left h.1)
    have back := J.fits_right _ _ next_edge.symm (fun h => off_right h.1)
    rw [outside_face] at front
    rw [inside_face] at back
    exact fun eq => different (J.seam.right (front.symm.trans (eq.trans back)))

theorem nextA : (nextEdge J).a = g (site 1) := by
  have front := J.fits_right _ _ next_edge (fun h => off_left h.1)
  exact front.trans (congrArg g outside_face)

theorem nextB : (nextEdge J).b = g tip := by
  have back := J.fits_right _ _ next_edge.symm (fun h => off_right h.1)
  exact back.trans (congrArg g inside_face)

theorem next_separate : ¬ U.Adj (nextEdge J).a (nextEdge J).b := by
  rw [nextA, nextB]
  exact fun h => separated (J.swap.induced.mp h)

include J matchUp in
theorem center : (nextEdge J).a = f (Bisect.kept B.a) :=
  (nextA J).trans (matchUp 1).symm

/-- The drawing keeps precisely the old edges other than xy.
The neighbors of each new vertex come from its role on the wheel. -/
structure Layout (J : Sewn (B.opening no) patch f g U) : Prop where
  old : ∀ i j, U.Adj (f (Bisect.kept i)) (f (Bisect.kept j)) ↔
    G.Adj i j ∧ ¬ Flip.cut x y i j
  fresh : ∀ i, nbr U (g (added i)) = (neighbors i).toFinset.image g

theorem layout : Layout J where
  old _ _ := J.induced.trans B.old
  fresh i := by rw [J.swap.off (interior i), WheelPatch.layout]

theorem new_degree (H : Layout J) (i : Fin 13) :
    (nbr U (g (added i))).card = if i = 2 then 8 else 5 := by
  rw [H.fresh, card_image_of_injective _ J.seam.right,
    List.toFinset_card_of_nodup (unique i), count]

end Attachment

end WheelChain

end SimpleGraph.Contacts
