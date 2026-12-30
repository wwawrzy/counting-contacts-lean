/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Internal
import MdsLean.Contacts.Sphere

/-!
# Walking between faces without crossing the forest

Deleting the dual edges corresponding to a primal forest preserves dual
connectivity. If a boundary existed, each vertex of that boundary would see
both a change into and a change out of the selected faces. A boundary vertex
of greatest forest height cannot have two forest neighbours on the boundary.
This is the discrete counterpart of cutting the sphere along a forest.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {R : Finset V}

namespace Sphere

variable (S : Sphere T)

/-- A nonempty proper subset of a link has an outgoing step. -/
theorem exit_link (x : V) (p : V → Prop) {y z : V}
    (hy : T.Adj x y) (hz : T.Adj x z) (hp : p y) (hn : ¬ p z) :
    ∃ w, T.Adj x w ∧ p w ∧ ¬ p (S.next x w) := by
  by_contra! h
  exact hn (S.around x p hy hz hp h)

/-- A vertex sees the boundary exactly when not all its incident faces have
the same truth value. -/
def Mixed (T : SimpleGraph V) (p : V → V → Prop) (x : V) : Prop :=
  ∃ y z, T.Adj x y ∧ T.Adj x z ∧ p x y ∧ ¬ p x z

/-- If the ends of the dart see opposite sides, both are on the boundary. -/
theorem mixed_at (p : V → V → Prop)
    (turn : ∀ {x y}, T.Adj x y → (p x y ↔ p y (S.next x y)))
    {x y : V} (he : T.Adj x y) (hd : ¬ (p x y ↔ p y x)) : Mixed T p x := by
  have hh := turn he.symm
  by_cases h : p x y
  · exact ⟨y, _, he, S.second he.symm, h, fun h' => hd (iff_of_true h (hh.mpr h'))⟩
  · have hy : p y x := by by_contra hc; exact hd (iff_of_false h hc)
    exact ⟨_, y, S.second he.symm, he, hh.mp hy, h⟩

/-- At each boundary vertex there is a forest neighbour on the boundary
of each orientation. -/
theorem boundary_step (F : Forest T f R) (p : V → V → Prop)
    (turn : ∀ {x y}, T.Adj x y → (p x y ↔ p y (S.next x y)))
    (pass : ∀ {x y}, T.Adj x y → y ∉ F.near x → (p x y ↔ p y x))
    {x : V} (hx : Mixed T p x) :
    ∃ w, w ∈ F.near x ∧ Mixed T p w ∧ ¬ p x w := by
  obtain ⟨y, z, hy, hz, hp, hn⟩ := hx
  obtain ⟨u, hu, hpu, hnu⟩ := S.exit_link x (p x) hy hz hp hn
  let w := S.next x u
  have hw : T.Adj x w := S.first hu
  have hpx : p w x := by
    have e := (turn (S.second hu)).mp ((turn hu).mp hpu)
    rwa [S.face hu] at e
  have ne : ¬ (p w x ↔ p x w) := fun h => hnu (h.mp hpx)
  exact ⟨w, by by_contra h; exact ne (pass hw h).symm,
    S.mixed_at p turn hw.symm ne, hnu⟩

/-- Locally constant labels across non-forest edges are constant on every link. -/
theorem no_boundary (F : Forest T f R) (p : V → V → Prop)
    (turn : ∀ {x y}, T.Adj x y → (p x y ↔ p y (S.next x y)))
    (pass : ∀ {x y}, T.Adj x y → y ∉ F.near x → (p x y ↔ p y x))
    (x : V) : ¬ Mixed T p x := by
  intro hx
  let A := univ.filter (Mixed T p)
  obtain ⟨a, ha, hmax⟩ := exists_max_image A F.ht ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have unique (w) (h : w ∈ F.near a) (hw : Mixed T p w) : F.up a = w := by
    rcases (F.mem_near a w).mp h with ⟨hn, hu⟩ | ⟨_, hu⟩
    · have hlt := (F.step w hn).2
      rw [hu] at hlt
      exact (hlt.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _, hw⟩))).elim
    · exact hu
  have ma := (mem_filter.mp ha).2
  obtain ⟨u, hu, hmu, hnu⟩ := S.boundary_step F p turn pass ma
  let q := fun v w => ¬ p v w
  have mq : Mixed T q a := by
    obtain ⟨y, z, hy, hz, hp, hn⟩ := ma
    exact ⟨z, y, hz, hy, hn, not_not.mpr hp⟩
  obtain ⟨v, hv, hmv, hnv⟩ := S.boundary_step F q
    (fun h => not_congr (turn h)) (fun h he => not_congr (pass h he)) mq
  have hmv' : Mixed T p v := by
    obtain ⟨y, z, hy, hz, hp, hn⟩ := hmv
    exact ⟨z, y, hz, hy, not_not.mp hn, hp⟩
  have e := (unique u hu hmu).symm.trans (unique v hv hmv')
  exact hnv (e ▸ hnu)

/-- A predicate on faces which propagates through all uncut edges propagates
between arbitrary faces. -/
theorem dual_connected (F : Forest T f R) (p : V → V → Prop)
    (turn : ∀ {x y}, T.Adj x y → (p x y ↔ p y (S.next x y)))
    (pass : ∀ {x y}, T.Adj x y → y ∉ F.near x → (p x y ↔ p y x))
    {x y u v : V} (hxy : T.Adj x y) (huv : T.Adj u v) (hp : p x y) : p u v := by
  have link {a b c} (hab : T.Adj a b) (hac : T.Adj a c) (hb : p a b) : p a c := by
    by_contra hn
    exact S.no_boundary F p turn pass a ⟨b, c, hab, hac, hb, hn⟩
  have aux : ∀ z, T.Reachable x z → ∀ w, T.Adj z w → p z w := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact fun w h => link hxy h hp
    | tail _ he ih => exact fun w h => link (S.second he) h ((turn he).mp (ih _ he))
  exact aux u (S.connected x u) v huv

end Sphere

end SimpleGraph.Contacts
