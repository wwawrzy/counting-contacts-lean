/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.WheelSteps
import MdsLean.Contacts.Layers

/-!
# Lemma 3.2 for r = 5. One surrounded wheel

The rim edge ab faces the new vertex u. The next edge of the surrounding
cycle is uv. Subdivide ab and uv, then exchange the diagonal bu for the
edge between the two new vertices. This lengthens both cycles by one.
Both centers gain one neighbor and every vertex of either cycle has
degree five.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} [Fintype V] {T : SimpleGraph V} {a b u v c z : V}

/-- Two successive edges and the oriented faces used in one step.
The wheel center is c and the exterior vertex is z. -/
structure WheelStrip (T : SimpleGraph V) (a b u v c z : V) where
  S : Sphere T
  ab : T.Adj a b
  uv : T.Adj u v
  toward : S.next a b = u
  inward : S.next b a = c
  outward : S.next u v = z
  back : S.next v u = b
  separate : ¬ T.Adj b z
  distinct : [a, b, u, v, c, z].Nodup

namespace WheelStrip

variable (P : WheelStrip T a b u v c z)

def inner : Bisect T a b where
  S := P.S
  edge := P.ab
  diff := by
    rw [P.toward, P.inward]
    have h := P.distinct
    simp at h
    tauto

theorem leftA : P.inner.a = u := P.toward
theorem leftB : P.inner.b = c := P.inward

theorem carry :
    P.inner.graph.Adj (some u) (some v) ∧
    P.inner.sphere.next (some u) (some v) = some z ∧
    P.inner.sphere.next (some v) (some u) = some b := by
  have h := P.distinct
  simp at h
  have h1 := P.inner.keep_face P.uv P.outward (.inl ⟨by grind, by grind, by grind⟩)
  have h2 := P.inner.keep_face P.uv.symm P.back (.inl ⟨by grind, by grind, by grind⟩)
  exact ⟨h1.1, h1.2, h2.2⟩

def outer : Bisect P.inner.graph (some u) (some v) where
  S := P.inner.sphere
  edge := P.carry.1
  diff := by
    rw [P.carry.2.1, P.carry.2.2]
    have h := P.distinct
    simp at h
    exact mt Option.some.inj (by grind)

theorem rightA : P.outer.a = some z := P.carry.2.1
theorem rightB : P.outer.b = some b := P.carry.2.2

/-- Old vertices have two nested `some` constructors after the subdivisions. -/
abbrev old (i : V) : Option (Option V) := some (some i)

/-- The two triangles incident with bu after the subdivisions. -/
theorem middle :
    P.outer.graph.Adj (old b) (old u) ∧
    P.outer.sphere.next (old b) (old u) = some none ∧
    P.outer.sphere.next (old u) (old b) = none := by
  have h := P.distinct
  simp at h
  have turn := P.inner.sphere.face P.inner.second_edge
  rw [P.inner.second_left, P.leftA] at turn
  have edge := P.inner.sphere.second P.inner.second_edge
  rw [P.inner.second_left, P.leftA] at edge
  have saved := P.outer.keep_face edge turn (.inr ⟨by simp; grind, by simp; grind, by simp⟩)
  have other := P.outer.sphere.face P.outer.first_edge.symm
  rw [P.outer.first_right, P.rightB] at other
  exact ⟨saved.1, saved.2, other⟩

def exchange : Flip P.outer.graph (old b) (old u) where
  S := P.outer.sphere
  edge := P.middle.1
  diff := by rw [P.middle.2.1, P.middle.2.2]; simp
  fresh := by
    rw [P.middle.2.1, P.middle.2.2, adj_comm, P.outer.new_edge, P.outer.mem, P.rightA, P.rightB]
    simp

theorem newRim : P.exchange.a = some none := P.middle.2.1
theorem newOuter : P.exchange.b = none := P.middle.2.2

/-- The first halves of the two edges form a new strip of the same kind. -/
def extend : WheelStrip P.exchange.graph (old a) (some none) (old u) none (old c) (old z) := by
  have h := P.distinct
  simp at h
  have front := P.inner.first_left.trans (congrArg some P.leftA)
  have back := P.inner.first_right.trans (congrArg some P.leftB)
  have saved := P.outer.keep_face P.inner.first_edge front
    (.inr ⟨by simp; grind, by simp, by simp; grind⟩)
  have reverse := P.outer.keep_face P.inner.first_edge.symm back
    (.inr ⟨by simp, by simp; grind, by simp; grind⟩)
  have far := P.outer.first_left.trans (congrArg some P.rightA)
  refine ⟨P.exchange.sphere, P.exchange.retained saved.1 (by simp [Flip.cut, old]),
    P.exchange.retained P.outer.first_edge (by simp [Flip.cut, old]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.exchange.unchanged saved.1 saved.2
      (by simp [Flip.cut, old]) (by simp [Flip.cut, old]; grind)
  · exact P.exchange.unchanged reverse.1 reverse.2
      (by simp [Flip.cut, old]; grind) (by simp [Flip.cut, old])
  · exact P.exchange.unchanged P.outer.first_edge far
      (by simp [Flip.cut, old]) (by simp [Flip.cut, old]; grind)
  · have eq := P.exchange.step_by
    rw [P.newOuter, P.newRim] at eq
    exact eq
  · intro he
    rcases he with he | he
    · have h1 := (P.outer.old.mp he.1).1
      have h2 := P.inner.new_edge.mp h1
      rw [P.inner.mem, P.leftA, P.leftB] at h2
      grind
    rw [P.newRim, P.newOuter] at he
    simp [Flip.cut, old] at he
  simp [old]
  grind

theorem new_degrees :
    (nbr P.exchange.graph (some none)).card = 5 ∧ (nbr P.exchange.graph none).card = 5 := by
  have ha := P.exchange.degree_change (some none)
  have hb := P.exchange.degree_change none
  rw [P.newRim, P.newOuter, P.outer.old_degree, P.rightA, P.rightB, P.inner.new_degree] at ha
  rw [P.newRim, P.newOuter, P.outer.new_degree] at hb
  simp [old] at ha hb
  exact ⟨ha, hb⟩

theorem old_degree (i : V) :
    (nbr P.exchange.graph (old i)).card = (nbr T i).card + if i = c ∨ i = z then 1 else 0 := by
  have h := P.distinct
  simp at h
  have step := P.exchange.degree_change (old i)
  unfold old at *
  rw [P.newRim, P.newOuter, P.outer.old_degree, P.rightA, P.rightB, P.inner.old_degree,
    P.leftA, P.leftB] at step
  simp only [Option.some.injEq, Option.some_ne_none, or_self, if_false, add_zero] at step
  split_ifs at step ⊢ <;> grind

/-- The initial strip of the icosahedron. -/
def initial : WheelStrip Layers.valid12.graph 1 2 7 8 0 11 where
  S := Layers.valid12.sphere
  ab := by change (2 : Fin 12) ∈ Layers.layers12 1; decide
  uv := by change (8 : Fin 12) ∈ Layers.layers12 7; decide
  toward := by change RingCode.next Layers.layers12 1 2 = 7; decide
  inward := by change RingCode.next Layers.layers12 2 1 = 0; decide
  outward := by change RingCode.next Layers.layers12 7 8 = 11; decide
  back := by change RingCode.next Layers.layers12 8 7 = 2; decide
  separate := by change (11 : Fin 12) ∉ Layers.layers12 2; decide
  distinct := by decide

end WheelStrip
end SimpleGraph.Contacts
