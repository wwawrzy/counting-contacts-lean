/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Consistency

/-!
# The necessary direction of Grünbaum–Motzkin

Sum the four coordinates of the transported unit weight over all darts.
Reversal equates coordinates one and two. The link rotation equates the last
three. The total number of darts is therefore divisible by four. Since it is
6s + 12, the number s of degree-six vertices is even. This proof uses neither
polyhedral duality nor an assumed parity theorem.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type*}

variable [Fintype V] {T : SimpleGraph V} {s : ℕ}

theorem darts_congr {f g : V → V → ℕ} (h : ∀ i j, T.Adj i j → f i j = g i j) :
    darts T f = darts T g :=
  sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j (mem_nbr.mp hj)

namespace Sphere

variable (S : Sphere T)

theorem shift_sum (w : V → V → ℕ) :
    darts T (fun x y => w x (S.next x y)) = darts T w :=
  sum_congr rfl fun x _ => S.ring_sum x (w x)

include S in
theorem four_divides (h : ThreeSix T s) : ∃ t, (∑ x, (nbr T x).card) = 4 * t := by
  obtain ⟨g, hr, hf⟩ := S.consistent h
  let a := fun x y => (g x y).a
  let b := fun x y => (g x y).b
  let c := fun x y => (g x y).c
  let d := fun x y => (g x y).d
  have ab : darts T a = darts T b := by
    refine (darts_swap T a).symm.trans (darts_congr ?_)
    intro i j he
    exact (congrArg Frame.a (hf i j he))
  have bc : darts T b = darts T c := by
    refine (S.shift_sum b).symm.trans (darts_congr ?_)
    intro i j he
    exact (congrArg Frame.b (hr i j he))
  have cd : darts T c = darts T d := by
    refine (S.shift_sum c).symm.trans (darts_congr ?_)
    intro i j he
    exact (congrArg Frame.c (hr i j he))
  have total : darts T (fun x y => a x y + b x y + c x y + d x y) =
      ∑ x, (nbr T x).card := by
    have e (x y) : a x y + b x y + c x y + d x y = 1 := (g x y).one
    simp [darts, e]
  refine ⟨darts T a, ?_⟩
  simp only [darts, sum_add_distrib] at ab bc cd total ⊢
  omega

end Sphere

/-- Only the existence direction of the cited characterization remains
necessary for lower bounds. The two obstructions are proved here. -/
theorem threeSix_necessary (h : HasThreeSix s) : Even s ∧ s ≠ 2 := by
  obtain ⟨W, _, U, ⟨S⟩, h⟩ := h
  obtain ⟨t, ht⟩ := S.four_divides h
  have hn := h.size
  have he := h.sum
  constructor
  · exact ⟨s / 2, by omega⟩
  · intro hs
    obtain ⟨A, ha, _, h6, _⟩ := h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
    have hdeg := k_le_labels U id x
    rw [k_id, h6 x hx] at hdeg
    omega

end SimpleGraph.Contacts
