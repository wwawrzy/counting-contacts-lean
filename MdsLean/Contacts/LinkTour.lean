/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Orbit

/-!
# Indexing a full turn at a vertex of a triangulation
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

open Function

/-- A positive, cyclic ordering of the link, starting at an arbitrary dart. -/
structure Tour (S : Sphere T) (o : V) (n : ℕ) (p : ℕ → V) : Prop where
  size : n = (nbr T o).card
  edge : T.Adj o (p 0)
  next : ∀ i, S.next o (p i) = p (i+1)

namespace Tour

variable {p : ℕ → V} (R : Tour S o n p)

theorem start (S : Sphere T) (h : T.Adj o x) :
    ∃ p, Tour S o (nbr T o).card p ∧ p 0 = x :=
  ⟨fun i => (S.next o)^[i] x,⟨rfl,h,fun i => (iterate_succ_apply' _ _ _).symm⟩,rfl⟩

include R

theorem iter (i : ℕ) : p i = (S.next o)^[i] (p 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',← ih,R.next]

theorem adj (i : ℕ) : T.Adj o (p i) := by
  rw [R.iter i]
  exact S.iter_adj R.edge _

theorem pos : 0 < n := by
  rw [R.size]
  exact card_pos.mpr ⟨_,mem_nbr.mpr R.edge⟩

theorem rotate (t : ℕ) : Tour S o n (fun i => p (t+i)) :=
  ⟨R.size,R.adj _,fun i => by rw [R.next,add_assoc]⟩

theorem inj (ha : a < n) (hb : b < n) (e : p a = p b) : a = b := by
  have hn : n = minimalPeriod (S.next o) (p 0) := R.size.trans (S.period R.edge).symm
  rw [hn] at ha hb
  rw [R.iter a,R.iter b] at e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp e

theorem wrap (i : ℕ) : p (n+i) = p i := by
  have hn : n = minimalPeriod (S.next o) (p 0) := R.size.trans (S.period R.edge).symm
  rw [R.iter (n+i), R.iter i,add_comm,iterate_add_apply,hn]
  exact congrArg ((S.next o)^[i]) (isPeriodicPt_minimalPeriod (S.next o) (p 0))

theorem cover (h : T.Adj o x) : ∃ i < n, p i = x := by
  obtain ⟨i,hi⟩ := S.reach_step R.edge h
  refine ⟨i % n,Nat.mod_lt _ R.pos,?_⟩
  rw [R.iter,R.size,← S.period R.edge]
  exact iterate_mod_minimalPeriod_eq.trans hi

theorem side (i : ℕ) : T.Adj (p i) (p (i+1)) := by
  rw [← R.next]
  exact S.second (R.adj i)

end Tour

end Wagner

end SimpleGraph.Contacts
