/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Sphere

/-!
# Counting darts around triangular faces

Rotation around a vertex and reversal both permute the darts. Hence adding a
function over the three sides of the incident face multiplies its sum by three.
This gives the planar bipartite bound directly from a triangulation.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V}

/-- Sum a weight on the oriented edges of T. -/
def darts (T : SimpleGraph V) (w : V → V → ℕ) : ℕ :=
  ∑ x, ∑ y ∈ nbr T x, w x y

theorem darts_swap (T : SimpleGraph V) (w : V → V → ℕ) :
    darts T (fun x y => w y x) = darts T w := by
  unfold darts nbr
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

/-- A directed cut indicator, also for overlapping sets. -/
def mark (A B : Finset V) (x y : V) : ℕ := if x ∈ A ∧ y ∈ B then 1 else 0

theorem darts_mark (T : SimpleGraph V) (A B : Finset V) :
    darts T (mark A B) = arcs T A B := by
  unfold darts arcs
  conv_rhs => rw [show A = univ.filter (· ∈ A) by ext; simp]
  simp only [mark, sum_boole, Nat.cast_id]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · rw [if_pos hx]
    apply congrArg Finset.card
    ext y
    simp [hx, and_comm]
  · simp [hx]

namespace Sphere

variable (S : Sphere T)

/-- Summation is unchanged when each neighbour is replaced by its successor. -/
theorem ring_sum (x : V) (w : V → ℕ) :
    (∑ y ∈ nbr T x, w (S.next x y)) = ∑ y ∈ nbr T x, w y := by
  apply sum_bij' (fun y _ => S.next x y) (fun z _ => S.next z x)
  · exact fun _ h => mem_nbr.mpr (S.first (mem_nbr.mp h))
  · exact fun _ h => mem_nbr.mpr (S.second (mem_nbr.mp h).symm)
  · exact fun _ h => S.back (mem_nbr.mp h)
  · exact fun _ h => S.face (mem_nbr.mp h).symm
  · exact fun _ _ => rfl

theorem rotate_sum (w : V → V → ℕ) :
    darts T (fun x y => w y (S.next x y)) = darts T w := by
  have swap := darts_swap T (fun x y => w y (S.next x y))
  rw [← swap]
  unfold darts
  refine sum_congr rfl fun y _ => ?_
  apply sum_bij' (fun x _ => S.next x y) (fun z _ => S.next y z)
  · exact fun _ h => mem_nbr.mpr (S.second (mem_nbr.mp h).symm)
  · exact fun _ h => mem_nbr.mpr (S.first (mem_nbr.mp h))
  · exact fun _ h => S.face (mem_nbr.mp h).symm
  · exact fun _ h => S.back (mem_nbr.mp h)
  · exact fun _ _ => rfl

theorem faces_sum (w : V → V → ℕ) :
    darts T (fun x y => w x y + w y (S.next x y) + w (S.next x y) x) =
      3 * darts T w := by
  have h : darts T (fun x y => w (S.next x y) x) = darts T w := by
    refine Eq.trans ?_ (darts_swap T w)
    exact sum_congr rfl fun x _ => S.ring_sum x (fun y => w y x)
  have h' := S.rotate_sum w
  simp only [darts, sum_add_distrib] at h h' ⊢
  omega

include S in
/-- Each oriented face has at most one dart from X into its complement. -/
theorem cut_bound (X : Finset V) : arcs T X Xᶜ + 4 ≤ 2 * Fintype.card V := by
  have localLe (x y z : V) : mark X Xᶜ x y + mark X Xᶜ y z + mark X Xᶜ z x ≤ 1 := by
    by_cases h : x ∈ X <;> by_cases k : y ∈ X <;> by_cases l : z ∈ X <;>
      simp [mark, h, k, l]
  have hm := S.faces_sum (mark X Xᶜ)
  rw [darts_mark] at hm
  have hh : darts T (fun x y =>
        mark X Xᶜ x y + mark X Xᶜ y (S.next x y) + mark X Xᶜ (S.next x y) x)
      ≤ ∑ x, (nbr T x).card := by
    refine sum_le_sum fun x _ => ?_
    simpa using sum_le_sum (s := nbr T x) (fun y _ => localLe x y (S.next x y))
  have := S.size
  omega

end Sphere

end SimpleGraph.Contacts
