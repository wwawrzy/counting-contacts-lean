/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Merge

/-!
# Contracting an edge with exactly two common neighbours

Each of the four surviving sides of the two removed faces lifts the
corresponding dart on the collapsed quadrilateral. All other surviving
darts have a unique lift without using this local picture.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

open Flip

namespace Merge

variable [Fintype V] {T : SimpleGraph V} {x y i j k l : V} {p : V → C}
  (M : Merge T x y p)

theorem onto {u v : C} (h : (shrink T p).Adj u v) :
    ∃ i j, M.S.survives p i j ∧ p i = u ∧ p j = v := by
  obtain ⟨hne, i, j, rfl, rfl, he⟩ := h
  by_cases hh : M.S.survives p i j
  · exact ⟨i, j, hh, rfl, rfl⟩
  have hm := M.lost_iff.mpr ⟨he, hh⟩
  simp only [lost, mem_insert, mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hne M.kernel.eq).elim
  · exact (hne M.kernel.eq.symm).elim
  · exact ⟨_, _, M.survives_ay, rfl, M.kernel.eq.symm⟩
  · exact ⟨_, _, M.survives_bx, rfl, M.kernel.eq⟩
  · exact ⟨_, _, M.survives_xa, M.kernel.eq, rfl⟩
  · exact ⟨_, _, M.survives_yb, M.kernel.eq.symm, rfl⟩

theorem not_lost (h : M.S.survives p i j) : (i, j) ∉ M.lost :=
  fun he => (M.lost_iff.mp he).2 h

theorem left_conflict (hc : M.clean)
    (h : M.S.survives p x j) (h' : M.S.survives p y j) : False := by
  rcases hc j h.1 h'.1 with rfl | rfl
  · exact M.not_lost h' (by simp [lost])
  · exact M.not_lost h (by simp [lost])

theorem right_conflict (hc : M.clean)
    (h : M.S.survives p i x) (h' : M.S.survives p i y) : False := by
  rcases hc i h.1.symm h'.1.symm with rfl | rfl
  · exact M.not_lost h (by simp [lost])
  · exact M.not_lost h' (by simp [lost])

theorem unique (hc : M.clean) (h : M.S.survives p i j) (h' : M.S.survives p k l)
    (e : p i = p k) (e' : p j = p l) : i = k ∧ j = l := by
  rcases (M.kernel _ _).mp e with rfl | he
  · rcases (M.kernel _ _).mp e' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (M.right_conflict hc h h').elim
    · exact (M.right_conflict hc h' h).elim
  rcases (M.kernel _ _).mp e' with rfl | he'
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (M.left_conflict hc h h').elim
    · exact (M.left_conflict hc h' h).elim
  apply (h.2.1 _).elim
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | rfl | exact M.kernel.eq | exact M.kernel.eq.symm

def projection (hc : M.clean) : Projection T p where
  S := M.S
  together := by
    intro i j e hn
    rcases (M.kernel _ _).mp e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hn h).elim
    · exact M.edge
    · exact M.edge.symm
  mate := by
    intro i j k hj hk ej ek
    have hh := (M.kernel.cut_iff hj).mp ej
    have hh' := (M.kernel.cut_iff hk).mp ek
    unfold cut at hh hh'
    have := M.edge.ne
    grind
  onto := M.onto
  unique := M.unique hc

theorem size [Fintype C] (hn : Fintype.card C + 1 = Fintype.card V) :
    ((rows (nbr T)).filter fun e => M.S.survives p e.1 e.2).card + 12 = 6 * Fintype.card C := by
  have hf : ((rows (nbr T)).filter fun e => ¬ M.S.survives p e.1 e.2) = M.lost := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_rows, mem_nbr, M.lost_iff]
  have sum := card_filter_add_card_filter_not (s := rows (nbr T))
    (fun e => M.S.survives p e.1 e.2)
  rw [hf, M.lost_card, card_rows] at sum
  have := M.S.size
  omega

/-- The clean contraction is itself triangulated. -/
def sphere [Fintype C] (hc : M.clean) (hp : Function.Surjective p)
    (hn : Fintype.card C + 1 = Fintype.card V) : Sphere (shrink T p) :=
  (M.projection hc).sphere hp (M.size hn)

end Merge

end SimpleGraph.Contacts
