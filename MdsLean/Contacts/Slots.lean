/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Surgery

/-!
# Lemma 3.5. The link after deletion and insertion

In the cyclic list at x a deleted vertex gives a new neighbour if x starts
a marked side. Otherwise its entry is removed. Since the deleted centres
are independent there are no consecutive omissions. Each new neighbour
has a unique position in the old list.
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

/-- Position y in the old link at x represents u in the new link. -/
def Slot (x y u : V) : Prop :=
  T.Adj x y ∧ ((y ∈ live T X ∧ u = y) ∨ (E.Start x y ∧ u = E.S.opp y x))

/-- The dropped half of the quadrilateral incidences. -/
def Gap (x y : V) : Prop := y ∈ quads T X ∧ ¬ E.Start x y

/-- Two consecutive positions in the new link. -/
def Step (x u v : V) : Prop :=
  ∃ y z, E.Slot x y u ∧ E.Slot x z v ∧
    (z = E.S.next x y ∨ (E.Gap x (E.S.next x y) ∧ z = E.S.opp x y))

theorem slot_alive (h : E.Slot x y u) : u ∈ live T X := by
  rcases h.2 with ⟨hl, rfl⟩ | ⟨hs, rfl⟩
  · exact hl
  · exact mem_live (E.start_X (E.start_opp hs))

theorem slot_adj (h : E.Slot x y u) : (T ⊔ E.diagonals).Adj x u := by
  obtain ⟨he, h⟩ := h
  rcases h with ⟨_, rfl⟩ | ⟨hs, rfl⟩
  · exact .inl he
  · exact .inr ⟨y, hs, rfl⟩

theorem slot_of_adj (hu : u ∈ live T X) (h : (T ⊔ E.diagonals).Adj x u) :
    ∃ y, E.Slot x y u := by
  rcases h with h | ⟨y, hs, rfl⟩
  · exact ⟨u, h, .inl ⟨hu, rfl⟩⟩
  · exact ⟨y, (E.start_adj hs).symm, .inr ⟨hs, rfl⟩⟩

theorem slot_inj (h : E.Slot x y u) (h' : E.Slot x z u) : y = z := by
  obtain ⟨he, hc⟩ := h
  obtain ⟨he', hc'⟩ := h'
  rcases hc with ⟨_, rfl⟩ | ⟨h, rfl⟩ <;> rcases hc' with ⟨_, e⟩ | ⟨h', e⟩
  · exact e
  · exact (E.absent h' (e ▸ he)).elim
  · exact (E.absent h (e.symm ▸ he')).elim
  · exact E.distinct_diagonals h h' e

theorem slot_unique (h : E.Slot x y u) (h' : E.Slot x y v) : u = v := by
  rcases h.2 with ⟨l, rfl⟩ | ⟨s, rfl⟩ <;> rcases h'.2 with ⟨l', rfl⟩ | ⟨s', rfl⟩
  · rfl
  · exact (mem_compl.mp l s'.1).elim
  · exact (mem_compl.mp l' s.1).elim
  · rfl

theorem slot_not_gap (h : E.Slot x y u) : ¬ E.Gap x y := by
  intro g
  rcases h.2 with ⟨l, _⟩ | ⟨s, _⟩
  · exact (mem_compl.mp l) g.1
  · exact g.2 s

theorem slot_or_gap (h : T.Adj x y) : (∃ u, E.Slot x y u) ∨ E.Gap x y := by
  by_cases hd : y ∈ quads T X
  · by_cases hs : E.Start x y
    · exact .inl ⟨_, h, .inr ⟨hs, rfl⟩⟩
    · exact .inr ⟨hd, hs⟩
  · exact .inl ⟨_, h, .inl ⟨mem_compl.mpr hd, rfl⟩⟩

theorem gap_next (he : T.Adj x y) (g : E.Gap x y) :
    E.Slot x (E.S.next x y) (E.S.next x y) :=
  ⟨E.S.first he, .inl ⟨mem_live (E.link_in_X (mem_quads.mp g.1).1 (E.S.second he)), rfl⟩⟩

theorem step_exists (h : E.Slot x y u) : ∃ v, E.Step x u v := by
  rcases E.slot_or_gap (E.S.first h.1) with ⟨v, hv⟩ | g
  · exact ⟨v, y, _, h, hv, .inl rfl⟩
  · exact ⟨_, y, _, h, E.gap_next (E.S.first h.1) g, .inr ⟨g, rfl⟩⟩

theorem step_unique (h : E.Step x u v) (h' : E.Step x u w) : v = w := by
  obtain ⟨i, j, hi, hj, hj'⟩ := h
  obtain ⟨k, l, hk, hl, hl'⟩ := h'
  have e := E.slot_inj hi hk
  subst k
  rcases hj' with rfl | ⟨h1, rfl⟩ <;> rcases hl' with rfl | ⟨h2, rfl⟩
  · exact E.slot_unique hj hl
  · exact (E.slot_not_gap hj h2).elim
  · exact (E.slot_not_gap hl h1).elim
  · exact E.slot_unique hj hl

theorem step_target (h : E.Step x u v) : v ∈ live T X ∧ (T ⊔ E.diagonals).Adj x v := by
  obtain ⟨_, _, _, hs, _⟩ := h
  exact ⟨E.slot_alive hs, E.slot_adj hs⟩

end FourFaces

end SimpleGraph.Contacts
