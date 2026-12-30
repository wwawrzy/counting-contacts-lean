/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Opening
import MdsLean.SimpleGraph.Minor.ContractibleEdge

/-!
# Lifting the quotient map of an edge contraction
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*}
  {G H T : SimpleGraph V} {U : SimpleGraph W}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

open EdgeContraction

variable [DecidableEq V]

/-- Every class has a unique representative different from the second
endpoint of the contracted edge. Choose the first endpoint for its class. -/
theorem lift_edge (he : G.Adj x y) :
    ∃ e : ContrVertex x y → V, e (contrMk x y x) = x ∧
      Opening (contrGraph G x y) (contrMk x y x) G e y := by
  let p := contrMk x y
  have ey : p y = p x := (contrMk_eq_u_iff x y y).mpr (.inr rfl)
  have ex (i) : ∃ t, t ≠ y ∧ p t = i := by
    obtain ⟨z,rfl⟩ := contrMk_surjective x y i
    by_cases hz : z = y
    · subst z; exact ⟨x,he.ne,ey.symm⟩
    exact ⟨z,hz,rfl⟩
  choose e ne eq using ex
  have inj := Function.LeftInverse.injective (show Function.LeftInverse p e from eq)
  have rep (t) (ht : t ≠ y) : e (p t) = t := by
    rcases (contrMk_eq_iff x y _ _).mp (eq (p t)) with h|h|h
    · exact h
    · exact (ht h.2).elim
    · exact (ne _ h.1).elim
  have un (t) (i) (hi : i ≠ p x) (h : p t = i) : t = e i := by
    have hn : t ≠ y := fun hty => hi (h.symm.trans ((congrArg p hty).trans ey))
    rw [← h,rep t hn]
  have lift {a b : V} {i j} (ha : p a = i) (hb : p b = j) (hn : i ≠ j) (h : G.Adj a b) :
      (contrGraph G x y).Adj i j := by
    rw [← ha,← hb] at hn ⊢
    exact contrGraph_adj_of_adj G x y h hn
  have hx := rep x he.ne
  refine ⟨e,hx,inj,ne,fun t => or_iff_not_imp_left.mpr fun ht => ⟨p t,rep t ht⟩,?_,?_,?_⟩
  · rw [hx]; exact he
  · intro i j hi hj
    constructor
    · intro h
      obtain ⟨a,b,ha,hb,h'⟩ := contrGraph_adj_imp_exists G x y h
      rwa [un a i hi ha,un b j hj hb] at h'
    · intro h
      exact lift (eq i) (eq j) (fun hij => h.ne (congrArg e hij)) h
  · intro i hi
    rw [hx]
    constructor
    · intro h
      obtain ⟨a,b,ha,hb,h'⟩ := contrGraph_adj_imp_exists G x y h
      rw [un b i hi hb] at h'
      rcases (contrMk_eq_u_iff x y a).mp ha with rfl|rfl
      · exact .inl h'
      · exact .inr h'
    · exact fun h => h.elim (lift rfl (eq i) hi.symm) (lift ey (eq i) hi.symm)

end Wagner

end SimpleGraph.Contacts
