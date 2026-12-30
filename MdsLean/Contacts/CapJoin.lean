/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Port
import MdsLean.Contacts.Examples

/-!
# Counting high-degree vertices when the two ends are joined

The selected interior vertices keep their degrees. Every former rim
vertex now meets the threshold by the complementary degree conditions.
The three sets of contributing vertices are disjoint.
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

/-- Take both interior sets and exactly one copy of the rim. -/
def contributors (A : Disk G) (f : W → M) (g : Z → M) (X : Finset W) (Y : Finset Z) :=
  (X ∪ A.rim).image f ∪ Y.image g

namespace Sewn

variable (J : Sewn A B f g U)
include J

omit [Fintype M] in
theorem contributor_count (hX : ReadyInside A r X) (hY : ReadyInside B r Y) :
    (contributors A f g X Y).card = X.card + A.rim.card + Y.card := by
  have ha : Disjoint X A.rim := Finset.disjoint_left.mpr fun i hi => (hX i hi).1
  have hb : Disjoint ((X ∪ A.rim).image f) (Y.image g) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,he⟩ := mem_image.mp hy
    exact (hY u hu).1 (J.seam.on_right he.symm)
  rw [contributors,card_union_of_disjoint hb,card_image_of_injective _ J.seam.left,
    card_image_of_injective _ J.seam.right,card_union_of_disjoint ha]

theorem contributor_degree (L : Port A true P x) (R : Port B false (complement r P) y)
    (he : ∀ j, f (x j) = g (y j)) (hX : ReadyInside A r X) (hY : ReadyInside B r Y)
    {z : M} (hz : z ∈ contributors A f g X Y) : r ≤ (nbr U z).card := by
  rcases mem_union.mp hz with hl|hr
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    rcases mem_union.mp hi with hi|hi
    · rw [J.off_degree (hX i hi).1]; exact (hX i hi).2
    · obtain ⟨j,rfl⟩ := (L.boundary i).mp hi
      have hh := J.on_degree (he j)
      have hd := L.degree j
      have hd' := R.degree j
      unfold complement at hd'
      omega
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    rw [J.swap.off_degree (hY u hu).1]
    exact (hY u hu).2

end Sewn

/-- Close the tube without any further changes at its interior vertices. -/
theorem Cap.join (L : Cap r true P w a) (R : Cap r false (complement r P) h b) :
    SingleHigh r (w + h + m) (a + m + b) := by
  obtain ⟨W, _, G, A, x, X, hl, hX, hw, hx⟩ := L
  obtain ⟨Z, _, H, B, y, Y, hr, hY, hz, hy⟩ := R
  obtain ⟨M, _, U, f, g, J, he⟩ := hl.glue hr
  refine ⟨M,inferInstance,U,J.sphere.plane,?_,?_⟩
  · have := J.seam.size
    have := hl.length
    omega
  · have hh := J.contributor_count hX hY
    rw [hl.length,hx,hy] at hh
    refine hh.ge.trans (heavy_card_of_subset ?_)
    intro z h
    rw [k_id]
    exact J.contributor_degree hl hr he hX hY h

end SimpleGraph.Contacts
