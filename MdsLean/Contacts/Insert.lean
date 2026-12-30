/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Tile

/-!
# Insertion of a vertex in a triangular face

At each corner, insert the new vertex between the forward and backward
boundary neighbours. At the new vertex, use the cyclic order of the three
corners.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Tile

variable [Fintype V] {T : SimpleGraph V} (A : Tile T) {i j : V} {u v : Option V}

def step : Option V → Option V → Option V
  | none, none => none
  | none, some i => some (A.fw i)
  | some i, none => some (A.bw i)
  | some i, some j => if A.side i j then none else some (A.S.next i j)

theorem new_side (h : A.side i j) : A.step (some i) (some j) = none := by
  rw [step, if_pos h]

theorem retained (h : ¬ A.side i j) : A.step (some i) (some j) = some (A.S.next i j) := by
  rw [step, if_neg h]

theorem face_rule (h : (fan T A.corners).Adj u v) :
    (fan T A.corners).Adj v (A.step u v) ∧ A.step v (A.step u v) = u := by
  rcases u with _ | i <;> rcases v with _ | j
  · exact (show False from h).elim
  · have hj := fan_left.mp h
    rw [step, A.new_side ⟨hj, rfl⟩]
    exact ⟨fan_some.mpr (A.fw_adj hj), rfl⟩
  · have hi := fan_right.mp h
    rw [step, step, A.fw_bw hi]
    exact ⟨fan_left.mpr (A.backward hi), rfl⟩
  · have he := fan_some.mp h
    by_cases hs : A.side i j
    · obtain ⟨hi, rfl⟩ := hs
      rw [A.new_side ⟨hi, rfl⟩, step, A.bw_fw hi]
      exact ⟨fan_right.mpr (A.forward hi), rfl⟩
    · rw [A.retained hs, A.retained (mt (A.next_side he).mpr hs), A.S.face he]
      exact ⟨fan_some.mpr (A.S.second he), rfl⟩

theorem first (h : (fan T A.corners).Adj u v) :
    (fan T A.corners).Adj u (A.step u v) := by
  obtain ⟨ha, he⟩ := A.face_rule h
  have hh := (A.face_rule ha).1
  rwa [he, adj_comm] at hh

theorem around_old (i : V) (p : Option V → Prop)
    (hu : (fan T A.corners).Adj (some i) u) (hv : (fan T A.corners).Adj (some i) v)
    (hp : p u) (hs : ∀ w, (fan T A.corners).Adj (some i) w → p w → p (A.step (some i) w)) :
    p v := by
  have seed : ∃ t, T.Adj i t ∧ p (some t) := by
    cases u with
    | none =>
      have hi := fan_right.mp hu
      exact ⟨A.bw i, A.turn hi ▸ A.S.first (A.fw_adj hi), hs none hu hp⟩
    | some j => exact ⟨j, hu, hp⟩
  obtain ⟨t, ht, hpt⟩ := seed
  have old {j : V} (he : T.Adj i j) : p (some j) := by
    refine A.S.around i (fun v => p (some v)) ht he hpt ?_
    intro w hw hq
    have hh := hs (some w) hw hq
    by_cases hx : A.side i w
    · obtain ⟨hi, rfl⟩ := hx
      rw [A.new_side ⟨hi, rfl⟩] at hh
      rw [A.turn hi]
      exact hs none hi hh
    · rwa [A.retained hx] at hh
  cases v with
  | some j => exact old hv
  | none =>
    have hi := fan_right.mp hv
    have ha := A.fw_adj hi
    have hh := hs (some (A.fw i)) ha (old ha)
    rwa [A.new_side ⟨hi, rfl⟩] at hh

theorem around (w : Option V) (p : Option V → Prop)
    (hu : (fan T A.corners).Adj w u) (hv : (fan T A.corners).Adj w v)
    (hp : p u) (hs : ∀ k, (fan T A.corners).Adj w k → p k → p (A.step w k)) :
    p v := by
  cases w with
  | some i => exact A.around_old i p hu hv hp hs
  | none =>
    rcases u with _ | i
    · exact (show False from hu).elim
    rcases v with _ | j
    · exact (show False from hv).elim
    exact A.orbit (fun t => p (some t)) (fan_left.mp hu) (fan_left.mp hv) hp
      (fun t ht h => hs (some t) ht h)

/-- The three new triangles replace the chosen face. -/
def insertSphere : Sphere (fan T A.corners) where
  next := A.step
  first := A.first
  second h := (A.face_rule h).1
  face h := (A.face_rule h).2
  around w p := A.around w p
  connected := fan_connected A.S.connected ⟨A.x, A.cx⟩
  size := by
    rw [fan_size, A.card, Fintype.card_option]
    have := A.S.size
    omega

/-- A new triangle has the original base and the added vertex. -/
theorem insert_third : A.insertSphere.next (some A.x) (some A.y) = none :=
  A.new_side ⟨A.cx, A.fw_x.symm⟩

end Tile

theorem Sphere.add_neighbours [Fintype V] {T : SimpleGraph V} (S : Sphere T)
    {x y : V} (h : T.Adj x y) {A : Finset V} (ha : A ⊆ {x, y, S.next x y}) :
    Plane (fan T A) :=
  (Tile.insertSphere ⟨S, x, y, h⟩).plane.mono (fan_mono le_rfl ha)

end SimpleGraph.Contacts
