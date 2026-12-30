/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.StepFaces

/-!
# Lemma 3.5. A single orbit at each survivor

Propagate a property through the old link. At an omitted position require it
at the next position instead. No two omissions are consecutive, so one pass
around the old link exhausts the new one.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {X : Finset V}
  {x y z u v w a b c : V}

namespace FourFaces

variable (E : FourFaces T f X)

/-- Closure under the new steps suffices to walk around the entire new link. -/
theorem step_around (p : V → Prop) (h1 : E.Slot x y u) (h2 : E.Slot x z v)
    (hu : p u) (hs : ∀ i j, E.Step x i j → p i → p j) : p v := by
  let good := fun w => ∀ j, E.Slot x w j → p j
  let r := fun w => good w ∧ (E.Gap x w → good (E.S.next x w))
  have start : r y := by
    refine ⟨?_, fun g => (E.slot_not_gap h1 g).elim⟩
    intro j hj
    exact E.slot_unique h1 hj ▸ hu
  have move (w : V) (he : T.Adj x w) (h : r w) : r (E.S.next x w) := by
    rcases E.slot_or_gap he with ⟨i, hi⟩ | hg
    · constructor
      · intro j hj
        exact hs i j ⟨w, _, hi, hj, .inl rfl⟩ (h.1 _ hi)
      · intro g j hj
        exact hs i j ⟨w, _, hi, hj, .inr ⟨g, rfl⟩⟩ (h.1 _ hi)
    · exact ⟨h.2 hg, fun g => (E.slot_not_gap (E.gap_next he hg) g).elim⟩
  exact (E.S.around x r h1.1 h2.1 start move).1 _ h2

/-- Fill unused arguments of the rotation with x. They are never used as
darts. At each dart the successor is uniquely determined by the slot rules. -/
theorem has_turn (x u : live T X) :
    ∃ v : live T X, E.result.Adj x u → E.Step x.val u.val v.val := by
  by_cases h : E.result.Adj x u
  · obtain ⟨y, hy⟩ := E.slot_of_adj u.property (show (T ⊔ E.diagonals).Adj x.val u.val from h)
    obtain ⟨v, hv⟩ := E.step_exists hy
    exact ⟨⟨v, (E.step_target hv).1⟩, fun _ => hv⟩
  · exact ⟨x, fun ha => (h ha).elim⟩

def turn (x u : live T X) : live T X := (E.has_turn x u).choose

theorem turn_step {i j : live T X} (h : E.result.Adj i j) :
    E.Step i.val j.val (E.turn i j).val := (E.has_turn i j).choose_spec h

theorem turn_first {i j : live T X} (h : E.result.Adj i j) :
    E.result.Adj i (E.turn i j) := (E.step_target (E.turn_step h)).2

theorem turn_second {i j : live T X} (h : E.result.Adj i j) :
    E.result.Adj j (E.turn i j) := by
  obtain ⟨_, _, hs, _, _⟩ := E.step_rotate i.property (E.turn_step h)
  exact E.slot_adj hs

theorem turn_face {i j : live T X} (h : E.result.Adj i j) :
    E.turn j (E.turn i j) = i :=
  Subtype.ext (E.step_unique (E.turn_step (E.turn_second h)) (E.step_rotate i.property (E.turn_step h)))

theorem turn_around (i : live T X) (p : ↥(live T X) → Prop) {j k : live T X}
    (hj : E.result.Adj i j) (hk : E.result.Adj i k) (hp : p j)
    (hs : ∀ w, E.result.Adj i w → p w → p (E.turn i w)) : p k := by
  let q := fun v => ∃ hv : v ∈ live T X, p ⟨v, hv⟩
  obtain ⟨y, hy⟩ := E.slot_of_adj j.property (show (T ⊔ E.diagonals).Adj i.val j.val from hj)
  obtain ⟨z, hz⟩ := E.slot_of_adj k.property (show (T ⊔ E.diagonals).Adj i.val k.val from hk)
  have he : q k.val := by
    refine E.step_around q hy hz ⟨j.property, hp⟩ ?_
    rintro u v huv ⟨hu, hpu⟩
    have hu' : E.result.Adj i ⟨u, hu⟩ := by
      obtain ⟨_, _, hv, _, _⟩ := huv
      exact E.slot_adj hv
    have eq := E.step_unique huv (E.turn_step hu')
    rw [eq]
    exact ⟨_, hs _ hu' hpu⟩
  exact he.choose_spec

end FourFaces

end SimpleGraph.Contacts
