/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Diagram
import MdsLean.Contacts.ParityReduction

/-!
# The two faces at ux in Lemma 3.5

Take the right square for the first two panels. Its four corners
v₁,v₂,v₃,v₄ are u,x,r₂,r₁. The third panel also shows the left
square, with corners l₁,l₂,x,u in this order. Each arrow keeps the
interior of the corresponding square on the right.

The indices of x,u,l₁,l₂,r₁,r₂ are 0,1,2,3,4,5. The two vertices
of degree four to be deleted are 6 and 7. A single vertex 8 on the
other side of the six-cycle completes the local drawing to a sphere.
Only the local hypotheses on the two faces are needed here.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Diagonal

/-- The order at each center is the order of the four corners in the picture. -/
def rings (i : Fin 9) : List (Fin 9) :=
  (#v[
    [1, 6, 3, 8, 5, 7],
    [0, 7, 4, 8, 2, 6],
    [1, 8, 3, 6],
    [2, 8, 0, 6],
    [1, 7, 5, 8],
    [0, 8, 4, 7],
    [2, 3, 0, 1],
    [1, 0, 5, 4],
    [2, 1, 4, 5, 0, 3]] : Vector (List (Fin 9)) 9).get i

theorem valid : RingCode.Valid rings := by decide +kernel

/-- Labels 0, 1 and 2 correspond to the pairs at the middle, right and left. -/
def color (i : Fin 9) : Fin 6 :=
  (#v[0, 0, 2, 2, 1, 1, 3, 4, 5] : Vector (Fin 6) 9).get i

def panel : Panel 9 where
  neighbors := rings
  rings := rings
  valid := valid
  reverse _ _ h := (valid.dart h).1
  sub _ _ h := h

def trees : Trees panel 6 where
  color := color
  root := (#v[0, 4, 2, 6, 7, 8] : Vector (Fin 9) 6).get
  parent := (#v[0, 0, 2, 2, 4, 4, 6, 7, 8] : Vector (Fin 9) 9).get
  height := (#v[0, 1, 0, 1, 0, 1, 0, 0, 0] : Vector ℕ 9).get
  onto := by decide
  same := by decide
  fixed := by decide
  step := by decide +kernel

/-- Only the six displayed corners belong to the retained set X. -/
def X : Finset (Fin 9) := univ.filter fun i => i.val < 6

theorem in_X (i : Fin 9) : i ∈ X ↔ i.val < 6 := by simp [X]

theorem centers (y : Fin 9) : y ∈ quads valid.graph X ↔ y = 6 ∨ y = 7 := by
  rw [mem_quads, in_X, valid.degree]
  exact (by decide : ∀ i : Fin 9, (¬ i.val < 6) ∧ (rings i).length = 4 ↔ i = 6 ∨ i = 7) y

/-- Each corner sees at most one vertex of each other displayed part. -/
theorem unique_label (i : Fin 9) (hi : i ∈ X) :
    Set.InjOn color (↑(other valid.graph color X i) : Set (Fin 9)) := by
  have check : ∀ i : Fin 9, i.val < 6 → ∀ a ∈ rings i, a.val < 6 → color a ≠ color i →
      ∀ b ∈ rings i, b.val < 6 → color b ≠ color i → color a = color b → a = b := by
    decide +kernel
  intro a ha b hb
  obtain ⟨⟨ma, ea⟩, na⟩ := mem_other.mp ha
  obtain ⟨⟨mb, eb⟩, nb⟩ := mem_other.mp hb
  exact check i ((in_X i).mp hi) a ea ((in_X a).mp ma) na b eb ((in_X b).mp mb) nb

/-- Check the hypotheses of the same diagonal operation as in Step 2. -/
def faces : FourFaces valid.graph color X where
  S := valid.sphere
  at_least_four := by rw [Fintype.card_fin]; decide
  link_in_X := by
    have check : ∀ y : Fin 9, (¬ y.val < 6) → ∀ x ∈ rings y, x.val < 6 := by decide
    intro y x hy he
    exact (in_X x).mpr (check y (mt (in_X y).mpr hy) x he)
  unique := fun {x} hx => unique_label x hx
  previous := by
    have check : ∀ y x : Fin 9, (y = 6 ∨ y = 7) → x ∈ rings y →
        (¬ (x ∈ rings y ∧ color x = color (RingCode.next rings y x)) ↔
          RingCode.next rings x y ∈ rings y ∧
            color (RingCode.next rings x y) = color (RingCode.next rings y
              (RingCode.next rings x y))) := by decide +kernel
    intro y x hy he
    simp only [Sphere.equalPairs, mem_filter, mem_nbr]
    exact check y x ((centers y).mp hy) he

/-- The two starts in each square are its first and third corners. -/
theorem starts (i y : Fin 9) :
    faces.Start i y ↔ (y = 6 ∧ (i = 2 ∨ i = 0)) ∨ (y = 7 ∧ (i = 1 ∨ i = 5)) := by
  simp only [FourFaces.Start, centers, Sphere.equalPairs, mem_filter, mem_nbr]
  exact (by decide +kernel : ∀ a b : Fin 9,
    ((b = 6 ∨ b = 7) ∧ a ∈ rings b ∧ color a = color (RingCode.next rings b a)) ↔
      (b = 6 ∧ (a = 2 ∨ a = 0)) ∨ (b = 7 ∧ (a = 1 ∨ a = 5))) i y

/-- The diagonal of the right square starts at v₁ = u. Starting at v₃ = r₂
gives its reverse. The diagonal of the left square is incident with x. -/
theorem corners :
    faces.Start 1 7 ∧ faces.S.opp 7 1 = 5 ∧ faces.Start 5 7 ∧ faces.S.opp 7 5 = 1 ∧
    faces.Start 0 6 ∧ faces.S.opp 6 0 = 2 ∧ faces.Start 2 6 ∧ faces.S.opp 6 2 = 0 := by
  have right : faces.Start 1 7 := (starts _ _).mpr (by decide)
  have left : faces.Start 0 6 := (starts _ _).mpr (by decide)
  have r : faces.S.opp 7 1 = 5 := rfl
  have l : faces.S.opp 6 0 = 2 := rfl
  exact ⟨right, r, r ▸ faces.start_opp right, by rw [← r, faces.start_inv right],
    left, l, l ▸ faces.start_opp left, by rw [← l, faces.start_inv left]⟩

/-- The entire list of new edges. No other diagonal is inserted. -/
theorem inserted (i j : Fin 9) :
    faces.diagonals.Adj i j ↔ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  obtain ⟨r, hr, r', hr', l, hl, l', hl'⟩ := corners
  constructor
  · rintro ⟨y, h, rfl⟩
    rcases (starts i y).mp h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact .inr (.inr (.inr ⟨rfl, hl'⟩))
    · exact .inr (.inr (.inl ⟨rfl, hl⟩))
    · exact .inl ⟨rfl, hr⟩
    exact .inr (.inl ⟨rfl, hr'⟩)
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨7, r, hr⟩
  · exact ⟨7, r', hr'⟩
  · exact ⟨6, l, hl⟩
  exact ⟨6, l', hl'⟩

/-- The displayed neighbors after both replacements, omitting the auxiliary vertex. -/
def displayed (i : Fin 9) : List (Fin 9) :=
  (#v[[1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 3], [0, 2],
    [1, 5], [0, 1, 4], [], [], []] : Vector (List (Fin 9)) 9).get i

/-- Apply the simultaneous surgery to the two faces, then restrict to the six corners. -/
theorem drawing (i j : Fin 9) (hi : i ∈ X) (hj : j ∈ X) :
    faces.result.Adj ⟨i, mem_live hi⟩ ⟨j, mem_live hj⟩ ↔ j ∈ displayed i := by
  change valid.graph.Adj i j ∨ faces.diagonals.Adj i j ↔ _
  rw [valid.edge, inserted]
  exact (by decide +kernel : ∀ a b : Fin 9, a.val < 6 → b.val < 6 →
    ((b ∈ rings a ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨
      (a = 2 ∧ b = 0)) ↔ b ∈ displayed a)) i j ((in_X _).mp hi) ((in_X _).mp hj)

/-- Only the right face causes a loss at x. It is charged to u. -/
theorem one_loss :
    faces.losses 0 = {7} ∧ faces.S.next 0 7 = 1 ∧ own valid.graph color X 0 = {1} := by
  refine ⟨?_, rfl, ?_⟩
  · ext i
    simp only [FourFaces.losses, mem_filter, centers, valid.edge, starts, mem_singleton]
    revert i
    decide +kernel
  ext i
  simp only [mem_own, in_X, valid.edge, mem_singleton]
  revert i
  decide +kernel

/-- The extra neighbor 8 used to close the outside is unchanged. Among
the displayed edges x loses two spokes and gains precisely one diagonal. -/
theorem degree :
    (nbr faces.result ⟨0, mem_live ((in_X 0).mpr (by decide))⟩).card + 1 =
      (nbr valid.graph 0).card ∧ (nbr valid.graph 0).card = 6 := by
  have count := faces.result_deg ⟨0, mem_live ((in_X 0).mpr (by decide))⟩
  dsimp only at count
  rw [one_loss.1, card_singleton] at count
  exact ⟨count, (valid.degree 0).trans rfl⟩

end Diagram.Diagonal

end SimpleGraph.Contacts
