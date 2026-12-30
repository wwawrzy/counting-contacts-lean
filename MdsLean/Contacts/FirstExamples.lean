/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Coefficients
import MdsLean.Contacts.Gluing

/-!
# The two examples in Figure 1
-/

open Finset
noncomputable section

namespace SimpleGraph.Contacts

/-- Figure 1a). A path on n vertices is one part, and two vertices adjacent to the whole path are
the other parts. All vertices of the path have two contacts, no matter how long it is. -/
theorem long_path {n : ℕ} (hn : 1 ≤ n) : (fanGraph 1 n).IsPlanar ∧
    Parts (fanGraph 1 n) (fanPart 1 n) ∧ ∀ i, k (fanGraph 1 n) (fanPart 1 n) (.inr i) = 2 := by
  refine ⟨fan_planar n, fanPart_parts 1 hn, fun i => le_antisymm ?_ (fanPart_contacts 1 n i)⟩
  have h := k_le_labels (fanGraph 1 n) (fanPart 1 n) (.inr i)
  rw [Fintype.card_option, Fintype.card_fin] at h
  omega

/-- The two vertices off the path have only one contact each.
The path is nonempty and all of it belongs to a single part. -/
theorem one_on_each_side {n : ℕ} (hn : 1 ≤ n) (i : Fin 2) :
    k (fanGraph 1 n) (fanPart 1 n) (.inl i) = 1 := by
  have only : foreign (fanGraph 1 n) (fanPart 1 n) (.inl i) = {none} := by
    ext c
    rw [mem_foreign, mem_singleton]
    constructor
    · rintro ⟨_, j | j, h, rfl⟩
      · exact h.elim
      · rfl
    · rintro rfl
      exact ⟨by simp [fanPart], .inr ⟨0, hn⟩, trivial, rfl⟩
  rw [k, only, card_singleton]

/-- The parts in Figure 1b). The path has six vertices and is divided into three parts with two
vertices each. The two vertices adjacent to the whole path are the other parts. -/
def figurePart : Fin 2 ⊕ Fin 6 → Fin 5 := Sum.elim ![3, 4] ![0, 0, 1, 1, 2, 2]

/-- The edges in Figure 1, in a form that can be computed. -/
def figureEdge : Fin 2 ⊕ Fin 6 → Fin 2 ⊕ Fin 6 → Bool
  | .inl _, .inl _ => false
  | .inr i, .inr j => decide (i.val + 1 = j.val) || decide (j.val + 1 = i.val)
  | _, _ => true

theorem figureEdge_iff (x y : Fin 2 ⊕ Fin 6) :
    (fanGraph 1 6).Adj x y ↔ figureEdge x y = true := by
  rcases x with x | x <;> rcases y with y | y
  · exact ⟨fun h => h.elim, fun h => by simp [figureEdge] at h⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · change (pathGraph 6).Adj x y ↔ _
    rw [pathGraph_adj]
    simp [figureEdge]

/-- Figure 1b). The two ends of the path have two contacts, and the other six vertices have three
contacts, although there are only five parts. -/
theorem divided_path : (fanGraph 1 6).IsPlanar ∧ Parts (fanGraph 1 6) figurePart ∧
    ∀ x, k (fanGraph 1 6) figurePart x = if x = .inr 0 ∨ x = .inr 5 then 2 else 3 := by
  refine ⟨fan_planar 6, ?_, fun x => ?_⟩
  · refine parts_of_propagate (by decide) fun p x y hf hx step => ?_
    have h : ∀ x y, figurePart x = figurePart y → x = y ∨ figureEdge x y = true := by
      decide +kernel
    rcases h x y hf with rfl | h
    · exact hx
    · exact step x y hf ((figureEdge_iff x y).mpr h) hx
  · have h2 : k (fanGraph 1 6) figurePart x =
        (((univ.filter fun y => figureEdge x y = true).image figurePart).erase
          (figurePart x)).card := by
      unfold k
      congr 1
      ext c
      rw [mem_foreign, mem_erase, mem_image]
      constructor
      · rintro ⟨h1, y, hy, rfl⟩
        exact ⟨h1, y, mem_filter.mpr ⟨mem_univ y, (figureEdge_iff x y).mp hy⟩, rfl⟩
      · rintro ⟨h1, y, hy, rfl⟩
        exact ⟨h1, y, (figureEdge_iff x y).mpr (mem_filter.mp hy).2, rfl⟩
    rw [h2]
    clear h2
    revert x
    decide +kernel

/-- In the second partition, only the two ends of the six-vertex path
fail to have three contacts. The other six vertices have three. -/
theorem six_with_three :
    (univ.filter fun x => k (fanGraph 1 6) figurePart x = 3).card = 6 := by
  simp_rw [divided_path.2.2]
  decide +kernel

end SimpleGraph.Contacts
