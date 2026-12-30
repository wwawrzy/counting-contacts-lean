/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Bisect

/-!
# Local changes to a triangulated wheel

A subdivision preserves a triangular face away from the subdivided edge.
A flip removes one neighbor at each end of the old diagonal and adds one
at each end of the new diagonal.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} [Fintype V] {T : SimpleGraph V} {x y i j k : V}

namespace Bisect

variable (B : Bisect T x y)

theorem second_edge : B.graph.Adj none (some y) :=
  B.new_edge.mpr (B.mem.mpr (.inr (.inl rfl)))

theorem second_left : B.sphere.next none (some y) = some B.a := by
  have ha : B.flip.S.next none (some y) = some B.a := congrArg some B.tile.fw_y
  exact B.flip.unchanged B.tile.cy ha
    (by simp [Flip.cut, B.xa.ne.symm, B.ya.ne.symm, B.edge.ne.symm]) (by simp [Flip.cut])

theorem second_right : B.sphere.next (some y) none = some B.b := by
  have h := B.flip.step_ya
  rw [B.fa, B.fb] at h
  exact h

theorem keep_face (h : T.Adj i j) (e : B.S.next i j = k)
    (apart : (i ≠ x ∧ j ≠ x ∧ k ≠ x) ∨ (i ≠ y ∧ j ≠ y ∧ k ≠ y)) :
    B.graph.Adj (some i) (some j) ∧ B.sphere.next (some i) (some j) = some k := by
  have old : ¬ B.tile.side i j := by
    rintro ⟨hi, hj⟩
    have hk : k = B.tile.bw i := e.symm.trans ((congrArg (B.S.next i) hj).trans (B.tile.turn hi))
    rcases B.tile.mem.mp hi with h' | h' | h' <;> rw [h'] at hj hk
    · rw [B.tile.fw_x] at hj
      change i = x at h'
      change j = y at hj
      tauto
    · rw [B.tile.bw_y] at hk
      change i = y at h'
      change k = x at hk
      tauto
    rw [B.tile.fw_z] at hj
    rw [B.tile.bw_z] at hk
    change j = x at hj
    change k = y at hk
    tauto
  have keep : ¬ Flip.cut x y i j := by unfold Flip.cut; tauto
  refine ⟨B.old.mpr ⟨h, keep⟩, B.flip.unchanged h
    ((B.tile.retained old).trans (congrArg some e)) ?_ ?_⟩ <;>
    simp only [Flip.cut, Option.some.injEq] <;> tauto

end Bisect

namespace Flip

variable (F : Flip T x y)

theorem degree_change (i : V) :
    (nbr F.graph i).card + (if i = x ∨ i = y then 1 else 0) =
      (nbr T i).card + (if i = F.a ∨ i = F.b then 1 else 0) := by
  by_cases hx : i = x
  · subst i
    have eq : nbr F.graph x = (nbr T x).erase y := by
      ext j
      simp [graph, cut, F.xa.ne, F.xb.ne, F.edge.ne, and_comm]
    simp only [eq, F.xa.ne, F.xb.ne, true_or, or_self, if_true, if_false, add_zero]
    exact card_erase_add_one (mem_nbr.mpr F.edge)
  by_cases hy : i = y
  · subst i
    have eq : nbr F.graph y = (nbr T y).erase x := by
      ext j
      simp [graph, cut, F.ya.ne, F.yb.ne, F.edge.ne.symm, and_comm]
    simp only [eq, F.ya.ne, F.yb.ne, or_true, or_self, if_true, if_false, add_zero]
    exact card_erase_add_one (mem_nbr.mpr F.edge.symm)
  rw [if_neg (not_or.mpr ⟨hx, hy⟩), add_zero]
  by_cases ha : i = F.a
  · subst i
    have eq : nbr F.graph F.a = insert F.b (nbr T F.a) := by
      ext j
      simp [graph, cut, hx, hy, F.ab, or_comm]
    rw [eq, card_insert_of_notMem (fun h => F.new_edge (mem_nbr.mp h)), if_pos (.inl rfl)]
  by_cases hb : i = F.b
  · subst i
    have eq : nbr F.graph F.b = insert F.a (nbr T F.b) := by
      ext j
      simp [graph, cut, hx, hy, F.ab.symm, or_comm]
    rw [eq, card_insert_of_notMem (fun h => F.new_edge (mem_nbr.mp h).symm), if_pos (.inr rfl)]
  have eq : nbr F.graph i = nbr T i := by
    ext j
    simp [graph, cut, hx, hy, ha, hb]
  rw [eq, if_neg (not_or.mpr ⟨ha, hb⟩), add_zero]

end Flip

end SimpleGraph.Contacts
