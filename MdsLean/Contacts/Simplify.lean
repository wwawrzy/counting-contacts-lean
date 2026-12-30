/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Clean

/-!
# Removing extra common neighbours before contraction

For each extra common neighbour z of x and y, flip xz. The new diagonal
touches neither x nor y. The edge yz still represents the image of xz in
the quotient. Induction therefore proves containment, without presupposing
a triangulation of the quotient.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

open Flip

variable [Fintype V] {T : SimpleGraph V} {x y z : V} {p : V → C}

namespace Flip

variable (F : Flip T x z)

theorem common_lt (hx : T.Adj x z) (hy : T.Adj y z)
    (ha : y ≠ F.a) (hb : y ≠ F.b) :
    (nbr F.graph x ∩ nbr F.graph y).card < (nbr T x ∩ nbr T y).card := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro w hw
    simp only [mem_inter, mem_nbr] at hw ⊢
    constructor
    · rcases hw.1 with h | h | h
      · exact h.1
      · exact (F.xa.ne h.1).elim
      · exact (F.xb.ne h.1).elim
    · rcases hw.2 with h | h | h
      · exact h.1
      · exact (ha h.1).elim
      · exact (hb h.1).elim
  · intro h
    have hh := mem_nbr.mp (mem_inter.mp (h (mem_inter.mpr ⟨mem_nbr.mpr hx, mem_nbr.mpr hy⟩))).1
    exact hh.elim (fun h => h.2 (.inl ⟨rfl, rfl⟩)) (F.no_added hx)

theorem keep_quotient (he : T.Adj x y) (hy : T.Adj y z) (e : p x = p y) :
    shrink T p ≤ shrink F.graph p := by
  have ha := F.retained hy (by simp [cut, he.ne.symm, hy.ne])
  rintro a b ⟨hne, i, j, rfl, rfl, h⟩
  refine ⟨hne, ?_⟩
  by_cases hn : cut x z i j
  · rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨y, _, e.symm, rfl, ha⟩
    · exact ⟨_, y, rfl, e.symm, ha.symm⟩
  · exact ⟨i, j, rfl, rfl, F.retained h hn⟩

end Flip

namespace Merge

variable (M : Merge T x y p)

/-- A dirty contraction admits a replacement with strictly smaller common
neighbourhood and at least the same quotient edges. -/
theorem improve (h : ¬ M.clean) :
    ∃ U : SimpleGraph V, Nonempty (Merge U x y p) ∧ shrink T p ≤ shrink U p ∧
      (nbr U x ∩ nbr U y).card < (nbr T x ∩ nbr T y).card := by
  unfold clean at h
  push Not at h
  obtain ⟨z, hx, hy, ha, hb⟩ := h
  have ea : y ≠ M.S.next x z := by
    intro e
    apply hb
    exact ((congrArg (fun w => M.S.next w x) e).trans (M.S.back hx)).symm
  have eb : y ≠ M.S.next z x := by
    intro e
    apply ha
    exact ((congrArg (M.S.next x) e).trans (M.S.face hx.symm)).symm
  let F : Flip T x z := ⟨M.S, hx, M.S.distinct M.large hx,
    M.S.flippable M.large hx M.edge.symm hy ea eb⟩
  have he := F.retained M.edge (by simp [cut, hy.ne, hx.ne])
  exact ⟨F.graph, ⟨⟨F.sphere, he, M.large, M.kernel⟩⟩,
    F.keep_quotient M.edge hy M.kernel.eq, F.common_lt hx hy ea eb⟩

theorem fill [Fintype C] {T : SimpleGraph V} (M : Merge T x y p) (hp : Function.Surjective p)
    (hn : Fintype.card C + 1 = Fintype.card V) : Fill (shrink T p) := by
  by_cases h : M.clean
  · exact ⟨_, le_rfl, ⟨M.sphere h hp hn⟩⟩
  obtain ⟨U, ⟨N⟩, hsub, hlt⟩ := M.improve h
  exact (fill N hp hn).mono hsub
termination_by (nbr T x ∩ nbr T y).card
decreasing_by exact hlt

end Merge

end SimpleGraph.Contacts
