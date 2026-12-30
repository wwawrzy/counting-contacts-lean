/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Sphere

/-!
# Cyclic neighbour lists for finite construction certificates

On a list without repetitions, moving to the position after the current
element, modulo the length, visits the entire list. This proves link
connectivity without enumerating any predicates on the vertices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace RingList

variable [DecidableEq V] {l : List V} {x y : V}

/-- Successor in a finite cyclic list, with an arbitrary default away from it. -/
def next (l : List V) (x : V) : V :=
  l.getD ((l.idxOf x + 1) % l.length) x

theorem at_pos (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    next l l[i] = l[(i+1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [next, hl.idxOf_getElem i hi,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt (i+1) (show 0 < l.length by omega))]
  rfl

theorem interval (hl : l.Nodup) (p : V → Prop)
    (hs : ∀ w ∈ l, p w → p (next l w)) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≤ j) (hp : p l[i]) : p l[j] := by
  induction j, hij using Nat.le_induction with
  | base => exact hp
  | succ j _ ih =>
    have hj' : j < l.length := by omega
    have hh := hs l[j] (List.getElem_mem hj') (ih hj')
    rw [at_pos hl hj'] at hh
    simpa only [Nat.mod_eq_of_lt hj] using hh

theorem around (hl : l.Nodup) (p : V → Prop) (hx : x ∈ l) (hy : y ∈ l)
    (hp : p x) (hs : ∀ w ∈ l, p w → p (next l w)) : p y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have he : l.length - 1 < l.length := by omega
  have ht := interval hl p hs hi he (by omega) hp
  have hh := hs _ (List.getElem_mem he) ht
  rw [at_pos hl he] at hh
  have h0 : 0 < l.length := by omega
  have hp0 : p l[0] := by
    simpa only [Nat.sub_add_cancel h0,Nat.mod_self] using hh
  exact interval hl p hs h0 hj (Nat.zero_le _) hp0

end RingList

end SimpleGraph.Contacts
