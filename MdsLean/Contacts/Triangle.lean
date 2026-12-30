/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Insert

/-!
# Starting triangles and two universal vertices

Stack inside a face incident with a fixed edge. Its ends remain universal
at every order. This also supplies the small exceptional examples.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

/-- The third corner on either side of an edge of the triangle. -/
def third3 (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

theorem third3_rule :
    ∀ x y : Fin 3, x ≠ y →
      x ≠ third3 x y ∧ y ≠ third3 x y ∧ third3 y (third3 x y) = x ∧
        ∀ z, x ≠ z → z = y ∨ z = third3 x y := by decide

theorem top_card [Fintype V] (i : V) :
    (nbr (⊤ : SimpleGraph V) i).card + 1 = Fintype.card V := by
  have h : nbr (⊤ : SimpleGraph V) i = univ.erase i := by
    ext j
    simp [ne_comm]
  rw [h, card_erase_add_one (mem_univ _), card_univ]

/-- On three vertices the two faces have opposite orientations. -/
def triangle : Sphere (⊤ : SimpleGraph (Fin 3)) where
  next := third3
  first {x y} h := (third3_rule x y h.ne).1
  second {x y} h := (third3_rule x y h.ne).2.1
  face {x y} h := (third3_rule x y h.ne).2.2.1
  around := by
    intro x p y z hy hz hp hs
    rcases (third3_rule x y hy.ne).2.2.2 z hz.ne with rfl | rfl
    · exact hp
    · exact hs y hy hp
  connected := by
    intro x y
    by_cases h : x = y
    · exact h ▸ Reachable.rfl
    · exact (show (⊤ : SimpleGraph (Fin 3)).Adj x y from h).reachable
  size := by
    have hc (i : Fin 3) : (nbr (⊤ : SimpleGraph (Fin 3)) i).card = 2 := by
      have := top_card i
      rw [Fintype.card_fin] at this
      omega
    simp [hc]

variable [Fintype V] {T : SimpleGraph V}

theorem Tile.full_x (A : Tile T) (h : (nbr T A.x).card + 1 = Fintype.card V) :
    (nbr (fan T A.corners) (some A.x)).card + 1 = Fintype.card (Option V) := by
  rw [fan_old_card, if_pos A.cx, Fintype.card_option, h]

theorem Tile.full_y (A : Tile T) (h : (nbr T A.y).card + 1 = Fintype.card V) :
    (nbr (fan T A.corners) (some A.y)).card + 1 = Fintype.card (Option V) := by
  rw [fan_old_card, if_pos A.cy, Fintype.card_option, h]

/-- A triangulation of every order at least three, with a distinguished
edge joining two universal vertices. -/
theorem stacked {n : ℕ} (hn : 3 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W) (A : Tile U),
      Fintype.card W = n ∧ (nbr U A.x).card + 1 = n ∧ (nbr U A.y).card + 1 = n := by
  induction n, hn using Nat.le_induction with
  | base =>
    let A : Tile (⊤ : SimpleGraph (Fin 3)) := ⟨triangle, 0, 1, by decide⟩
    exact ⟨Fin 3, inferInstance, ⊤, A, Fintype.card_fin _,
      (top_card A.x).trans (Fintype.card_fin _), (top_card A.y).trans (Fintype.card_fin _)⟩
  | succ n _ ih =>
    obtain ⟨W, _, U, A, hc, hx, hy⟩ := ih
    let B : Tile (fan U A.corners) := ⟨A.insertSphere, some A.x, some A.y, A.edge⟩
    have hn' := (Fintype.card_option (α := W)).trans (congrArg (· + 1) hc)
    exact ⟨Option W, inferInstance, _, B, hn',
      (A.full_x (hx.trans hc.symm)).trans hn', (A.full_y (hy.trans hc.symm)).trans hn'⟩

end SimpleGraph.Contacts
