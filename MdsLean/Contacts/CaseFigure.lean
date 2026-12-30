/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.ForbiddenFigure
import MdsLean.Contacts.SideMinor

/-!
# The two cases for marked common neighbors in Lemma 4.3

The four wavy edges in panel a give the quotient in panel b.
Panel c is the other possibility in the proof, with a marked center u.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Cases

/-- Order in panel a: a₁, a₂, z₀, …, z₄, g₁, …, g₄. -/
def neighbors (i : Fin 11) : List (Fin 11) :=
  (#v[[2,3,4,5,6], [2,3,4,5,6], [0,1,7], [0,1,7], [0,1,8], [0,1,9],
    [0,1,10], [2,3,8], [7,4,9], [8,5,10], [9,6]] : Vector (List (Fin 11)) 11).get i

def before : SimpleGraph (Fin 11) where
  Adj i j := j ∈ neighbors i
  symm := by
    change ∀ ⦃i j⦄, j ∈ neighbors i → i ∈ neighbors j
    decide +kernel
  loopless := ⟨by decide +kernel⟩

def chosen : Finset (Fin 11) := {0, 1}
def marked : Finset (Fin 11) := {2, 3, 4, 5, 6}

/-- Mark exactly the five common neighbors outside the orange pair. -/
theorem common : ∀ i, (i ∉ chosen ∧ ∀ a ∈ chosen, before.Adj a i) ↔ i ∈ marked := by
  change ∀ i, (i ∉ chosen ∧ ∀ a ∈ chosen, i ∈ neighbors a) ↔ i ∈ marked
  decide +kernel

/-- Distance from z₀ after deleting the two orange vertices. -/
def height (i : Fin 11) : ℕ := (#v[0,0,0,2,3,4,5,1,2,3,4] : Vector ℕ 11).get i

theorem connected : (before.induce {i | i ∉ chosen}).Connected := by
  let W : Set (Fin 11) := {i | i ∉ chosen}
  let H := before.induce W
  let root : ↥W := ⟨2, by change (2 : Fin 11) ∉ chosen; decide +kernel⟩
  have step : ∀ i : Fin 11, i ∉ chosen → i ≠ 2 →
      ∃ j, j ∉ chosen ∧ j ∈ neighbors i ∧ height j < height i := by decide +kernel
  have reach (x : ↥W) : H.Reachable x root := by
    suffices ∀ n : ℕ, ∀ y : ↥W, height y.val ≤ n → H.Reachable y root from
      this _ x le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y le
      by_cases eq : y.val = 2
      · have : y = root := Subtype.ext eq
        rw [this]
      obtain ⟨j, hj, e, d⟩ := step y.val y.property eq
      let z : ↥W := ⟨j, hj⟩
      exact (show H.Adj y z from e).reachable.trans
        (ih (height j) (lt_of_lt_of_le d le) z le_rfl)
  rw [connected_iff]
  exact ⟨fun x y => (reach x).trans (reach y).symm, ⟨root⟩⟩

/-- Each white vertex is contracted into the adjacent blue vertex zᵢ. -/
def target (i : Fin 11) : Fin 2 ⊕ Fin 5 :=
  (#v[.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4,
    .inr 1, .inr 2, .inr 3, .inr 4] : Vector (Fin 2 ⊕ Fin 5) 11).get i

def wave (i j : Fin 11) : Prop := 3 ≤ i.val ∧ i.val ≤ 6 ∧ j.val = i.val + 4

/-- No pair of distinct vertices other than the four wavy edges is identified. -/
theorem four : ∀ i j, i ≠ j ∧ target i = target j ↔ wave i j ∨ wave j i := by
  unfold wave
  decide +kernel

theorem parts : Parts before target := by
  refine parts_of_propagate ?_ fun p i j same hi step => ?_
  · change ∀ a, ∃ i, target i = a
    decide +kernel
  have h : ∀ i j, target i = target j → i = j ∨ j ∈ neighbors i := by decide +kernel
  rcases h i j same with rfl | edge
  · exact hi
  exact step i j same edge hi

/-- After contraction, z₀ through z₄ form the path in panel b.
All ten edges to the orange pair are still present. -/
theorem exact_shrink : shrink before target = fanGraph 1 5 := by
  have computed : ∀ i j : Fin 2 ⊕ Fin 5,
      (i ≠ j ∧ ∃ x y, target x = i ∧ target y = j ∧ y ∈ neighbors x) ↔
      Forbidden.drawn true i j = true := by decide +kernel
  ext i j
  rw [Forbidden.second]
  exact computed i j

theorem minor : (fanGraph 1 5).IsMinor before := by
  rw [← exact_shrink]
  exact Wagner.quotient_minor parts

/-- In the other case, u is the third upper vertex of K₃,₄. -/
theorem twelve : (completeBipartiteGraph (Fin 3) (Fin 4)).edgeFinset.card = 12 := by
  have eq := Forbidden.count (k := 3) (n := 4) Forbidden.first
  rw [degree_edge_count] at eq
  have value : Forbidden.incidences 3 4 false = 24 := by decide +kernel
  omega

end Diagram.Cases

end SimpleGraph.Contacts
