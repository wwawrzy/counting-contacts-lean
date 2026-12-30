/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ParityReduction

/-!
# Period of the rotation in a link

An auxiliary tool for the parity implication of Grünbaum–Motzkin. The single
orbit condition implies that the period at a neighbour is exactly the degree.
Any state whose period divides this degree can therefore be propagated
consistently around the link.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

open Function

variable [Fintype V] {T : SimpleGraph V} {x y : V}

namespace Sphere

variable (S : Sphere T)

theorem iter_adj (he : T.Adj x y) (i : ℕ) : T.Adj x ((S.next x)^[i] y) := by
  induction i with
  | zero => exact he
  | succ i ih => rw [iterate_succ_apply']; exact S.first ih

theorem reach_step (he : T.Adj x y) {z : V} (hz : T.Adj x z) :
    ∃ i : ℕ, (S.next x)^[i] y = z := by
  refine S.around x (fun w => ∃ i, (S.next x)^[i] y = w) he hz ⟨0, rfl⟩ ?_
  rintro w _ ⟨i, rfl⟩
  exact ⟨i+1, iterate_succ_apply' _ _ _⟩

theorem period (he : T.Adj x y) : minimalPeriod (S.next x) y = (nbr T x).card := by
  let f := S.next x
  let d := minimalPeriod f y
  obtain ⟨j, hj⟩ := S.reach_step he (S.second he.symm)
  have hp : IsPeriodicPt f (j + 1) y := by
    change (S.next x)^[j+1] y = y
    rw [iterate_succ_apply', hj, S.face he.symm]
  have hd : 0 < d := hp.minimalPeriod_pos (by omega)
  let u := fun i : ℕ => f^[i] y
  have inj : Set.InjOn u (↑(range d) : Set ℕ) :=
    fun _ hi _ hk e => (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hk)).mp e
  have eq : (range d).image u = nbr T x := by
    ext z
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact mem_nbr.mpr (S.iter_adj he i)
    · intro h
      obtain ⟨i, hi⟩ := S.reach_step he (mem_nbr.mp h)
      exact mem_image.mpr ⟨i % d, mem_range.mpr (Nat.mod_lt i hd),
        iterate_mod_minimalPeriod_eq.trans hi⟩
  rw [← eq, card_image_of_injOn inj, card_range]

/-- Transport a state along the whole link, respecting the wrap around. -/
theorem around_state (he : T.Adj x y) (step : C → C) (a : C)
    (periodic : IsPeriodicPt step (nbr T x).card a) :
    ∃ g : V → C, g y = a ∧ ∀ z, T.Adj x z → g (S.next x z) = step (g z) := by
  let f := S.next x
  let d := minimalPeriod f y
  have hd : 0 < d := by rw [show d = _ from S.period he]; exact card_pos.mpr ⟨y, mem_nbr.mpr he⟩
  have hp : IsPeriodicPt step d a := by rw [show d = _ from S.period he]; exact periodic
  have pick : ∀ z, ∃ i : ℕ, T.Adj x z → f^[i] y = z := by
    intro z
    by_cases h : T.Adj x z
    · obtain ⟨i, hi⟩ := S.reach_step he h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun ha => (h ha).elim⟩
  choose idx hidx using pick
  let g := fun z => step^[idx z] a
  have val (i : ℕ) : g (f^[i] y) = step^[i] a := by
    let j := idx (f^[i] y)
    have h : f^[j % d] y = f^[i % d] y :=
      iterate_mod_minimalPeriod_eq.trans ((hidx _ (S.iter_adj he i)).trans
        iterate_mod_minimalPeriod_eq.symm)
    have e : j % d = i % d := (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)).mp h
    exact (hp.iterate_mod_apply j).symm.trans (by rw [e, hp.iterate_mod_apply])
  refine ⟨g, val 0, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := S.reach_step he hz
  subst z
  change g (f (f^[i] y)) = step (g (f^[i] y))
  rw [← iterate_succ_apply' f i y, val, val, iterate_succ_apply']

end Sphere

end SimpleGraph.Contacts
