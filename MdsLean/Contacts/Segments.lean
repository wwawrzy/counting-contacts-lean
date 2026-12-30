/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.ArcBlocks
import MdsLean.Contacts.GapGroups

/-!
# Lemma 3.1. Draw the path next to the segments

The arc construction cuts the list at the marked endpoints in order.
The marked neighbors after the last cut, and all unmarked neighbors
at both ends, are included in the drawing. On the other side of the
path every vertex sees u.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {V C W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {S : Sphere T}
  {f : V → C} {v : V} {p : ℕ → V} {pos : ℕ → ℕ} {s n d : ℕ}
  {G : SimpleGraph W} {g : W → C} {j : V → W} {w : ℕ → W}

namespace PathReplacement

variable (R : PathReplacement T f v p pos s n G g j w)
  (D : GapGroups s n d) (M : MarkedLink S f v p pos d)
include R D M

omit [Fintype W] in
/-- On the list with u removed the path vertex w i is adjacent
to exactly its segment, including the unmarked vertices. -/
theorem segment_iff (i : ℕ) (hi : i < n) (a : ℕ) (ha : 0 < a) (hlt : a < (nbr T v).card) :
    G.Adj (w i) (j (p a)) ↔ GapGroups.segment pos (nbr T v).card s n i a := by
  have final := Nat.add_le_add_right D.room 1
  have cap := (M.arc.le final le_rfl).trans_lt M.last
  have right := Nat.add_le_add_right (Nat.mul_le_mul_right s hi) 1
  have left := Nat.add_le_add_right (Nat.mul_le_mul_right s hi.le) 1
  constructor
  · intro h
    obtain ⟨_, loc⟩ := R.only i hi _ (M.tour.adj a).ne.symm h
    rcases loc with eq | ⟨t, ht, lo, eq⟩ | ⟨last, rest⟩
    · exact (ha.ne (M.tour.inj M.tour.pos hlt eq)).elim
    · have eq' := M.tour.inj (ht.trans_lt ((M.arc.le right final).trans_lt cap)) hlt eq
      subst t
      exact ⟨ha, hlt, lo, .inr ht⟩
    have le : pos (n * s + 1) ≤ a := le_of_not_gt fun h => rest a ha h rfl
    exact ⟨ha, hlt, .inr ((M.arc.le left final).trans le), .inl last⟩
  rintro ⟨_, _, lo, up⟩
  by_cases small : a < pos (i * s + 1)
  · have eq := lo.resolve_right small.not_ge
    subst i
    exact R.front _ (by simpa using small.le)
  by_cases big : pos ((i + 1) * s + 1) < a
  · have eq := up.resolve_right big.not_ge
    rw [eq] at big
    rw [show i = n - 1 by omega, R.last]
    apply R.back _ (M.tour.adj a)
    intro t _ ht e
    exact ((ht.trans big).ne (M.tour.inj (ht.trans cap) hlt e))
  exact R.block i hi a (le_of_not_gt small) (le_of_not_gt big)

omit [Fintype W] in
/-- The two consecutive path vertices have exactly the marked boundary
in common on the list. The neighbor u is on the other side of the path. -/
theorem boundary {i a : ℕ} (hi : i + 1 < n) (ha : 0 < a) (hlt : a < (nbr T v).card) :
    G.Adj (w i) (j (p a)) ∧ G.Adj (w (i + 1)) (j (p a)) ↔ a = pos ((i + 1) * s + 1) := by
  rw [R.segment_iff D M _ (by omega) _ ha hlt, R.segment_iff D M _ hi _ ha hlt]
  exact D.shared M hi

omit [Fintype W] in
/-- The drawing assigns exactly one vertex of the path to each gap.
It is the unique vertex adjacent to both marks delimiting that gap. -/
theorem gap_owner {k : ℕ} (hk : k < d) :
    ∃! i, i < n ∧ G.Adj (w i) (j (p (pos (k + 1)))) ∧
      G.Adj (w i) (j (p (pos (k + 2)))) := by
  have paired (i : ℕ) (hi : i < n) :
      G.Adj (w i) (j (p (pos (k + 1)))) ∧ G.Adj (w i) (j (p (pos (k + 2)))) ↔
        i * s ≤ k ∧ k < GapGroups.stop s n d i := by
    have test (b) (hb : 0 < b) (hlt : b ≤ d + 1) :
        G.Adj (w i) (j (p (pos b))) ↔ b ∈ GapGroups.marks s n d i := by
      have positive := M.arc.mono hb hlt
      rw [M.arc.zero] at positive
      rw [R.segment_iff D M _ hi _ positive ((M.arc.le hlt le_rfl).trans_lt M.last)]
      exact D.mark_iff M hi hb hlt
    rw [test _ (by omega) (by omega), test _ (by omega) (by omega)]
    simp only [GapGroups.marks, mem_Icc]
    omega
  obtain ⟨i, ⟨hi, in_group⟩, unique⟩ := D.partition hk
  refine ⟨i, ⟨hi, (paired i hi).mpr in_group⟩, ?_⟩
  rintro h ⟨hh, edges⟩
  exact unique h ⟨hh, (paired h hh).mp edges⟩

end PathReplacement

/-- The drawing keeps the path, the fixed neighbor and exactly the
segments, and consecutive segments meet in just their common mark. -/
structure SegmentDrawing (S : Sphere T) (f : V → C) (v : V) (p : ℕ → V) (pos : ℕ → ℕ)
    (s n d : ℕ) (G : SimpleGraph W) (g : W → C) (j : V → W) (w : ℕ → W) : Prop
    extends PathReplacement T f v p pos s n G g j w where
  segment : ∀ i < n, ∀ a, 0 < a → a < (nbr T v).card →
    (G.Adj (w i) (j (p a)) ↔ GapGroups.segment pos (nbr T v).card s n i a)
  meeting : ∀ i, i + 1 < n → ∀ a, 0 < a → a < (nbr T v).card →
    (G.Adj (w i) (j (p a)) ∧ G.Adj (w (i + 1)) (j (p a)) ↔ a = pos ((i + 1) * s + 1))
  gaps : ∀ k < d, ∃! i, i < n ∧ G.Adj (w i) (j (p (pos (k + 1)))) ∧
    G.Adj (w i) (j (p (pos (k + 2))))

/-- The cuts are at the ends of the first n − 1 groups. The last
segment takes all remaining neighbors. -/
theorem draw_segments (M : MarkedLink S f v p pos d) (D : GapGroups s n d)
    (P : Parts T f) (pT : Paths T f) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (g : W → C) (j : V → W) (w : ℕ → W),
      Nonempty (Sphere G) ∧ Parts G g ∧ Paths G g ∧ SegmentDrawing S f v p pos s n d G g j w := by
  have a := M.arc.initial (Nat.add_le_add_right D.room 1)
  obtain ⟨W, _, G, g, j, w, B, Q, paths, R⟩ :=
    replace_arc D.positive (show 1 ≤ n by have := D.many; omega) a P pT
  exact ⟨W, inferInstance, G, g, j, w, B, Q, paths, R, R.segment_iff D M,
    (fun _ hi _ ha hlt => R.boundary D M hi ha hlt), fun _ hk => R.gap_owner D M hk⟩

end SimpleGraph.Contacts
