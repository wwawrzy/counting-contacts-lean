/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ChosenArc

/-!
# Lemma 3.1. Split a vertex along the chosen arc

Start with one triangle at u. At each step move the next intervening edge
to the new vertex. The fixed corner stays at u. Stop exactly at the chosen
boundary neighbor, so the two vertices share that neighbor and u. All
neighbors outside the initial arc stay with the old vertex.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] {T : SimpleGraph V} {S : Sphere T} {f : V → C}
  {v : V} {p : ℕ → V} {pos : ℕ → ℕ} {l t : ℕ}

namespace ChosenArc

variable (A : ChosenArc S f v p pos l)

def tile (A : ChosenArc S f v p pos l) : Tile T := ⟨S, v, p 0, A.adj 0 (Nat.zero_le _)⟩

/-- After t steps the two ends of the cut are p 0 and p t. The exact
adjacency formulas account for all neighbors, including unchosen ones. -/
structure Swept (A : ChosenArc S f v p pos l) (t : ℕ)
    {B : SimpleGraph (Option V)} (D : Slide B (repeatAt f v) (some v) none) : Prop where
  moving : D.a = some (p t)
  fixed : D.b = some (p 0)
  first : ∀ z, B.Adj none (some z) ↔ z = v ∨ ∃ i ≤ t, p i = z
  last : ∀ z, B.Adj (some v) (some z) ↔ T.Adj v z ∧ ∀ i, 0 < i → i < t → p i ≠ z
  before : ∀ i < t, D.S.next none (some (p i)) = some (p (i + 1))
  after : ∀ i, t ≤ i → i < pos l → D.S.next (some v) (some (p i)) = some (p (i + 1))
  transfer : Transfer (fan T A.tile.corners) B (repeatAt f v) (some v) none

include A in
theorem begin_sweep (hl : 1 ≤ l) :
    ∃ (B : SimpleGraph (Option V)) (D : Slide B (repeatAt f v) (some v) none), A.Swept 1 D := by
  let L := A.tile
  have ready : L.Ready f := A.ready hl
  have room : 1 ≤ pos l := by
    have := A.mono (show 0 < l by omega) le_rfl
    rwa [A.zero] at this
  have third : L.z = p 1 := A.next 0 room
  refine ⟨_, ready.seed, ⟨congrArg some (L.bw_x.trans third), ready.base, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    constructor
    · intro he
      rcases L.mem.mp he with hz | hz | hz
      · exact .inl hz
      · exact .inr ⟨0, by omega, hz.symm⟩
      exact .inr ⟨1, le_rfl, third.symm.trans hz.symm⟩
    rintro (rfl | ⟨i, hi, rfl⟩)
    · exact L.cx
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact L.cy
    rw [← third]
    exact L.cz
  · intro z
    exact ⟨fun h => ⟨h, fun i h1 h2 => by omega⟩, fun h => h.1⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact congrArg some (L.fw_y.trans third)
  · intro i hi hn
    have no : ¬ L.side v (p i) := by
      intro h
      have hh : p i = p 0 := h.2.trans L.fw_x
      have := A.simple hn.le (Nat.zero_le _) hh
      omega
    exact (L.retained no).trans (congrArg some (A.next i hn))
  exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ => rfl, rfl⟩

namespace Swept

variable {A : ChosenArc S f v p pos l} {B : SimpleGraph (Option V)}
  {D : Slide B (repeatAt f v) (some v) none} (E : A.Swept t D)
include E

theorem suffix (i : ℕ) (hi : t ≤ i) (hl : i ≤ pos l) :
    B.Adj (some v) (some (p i)) := by
  refine (E.last _).mpr ⟨A.adj _ hl, fun j _ hj he => ?_⟩
  have := A.simple (by omega : j ≤ pos l) hl he
  omega

/-- The next position has not wrapped around to u. Its vertex may
share a label with an earlier one, provided it is outside v's part. -/
theorem room (ht : t < pos l) : D.Room := by
  have move : D.w = some (p (t + 1)) := by rw [Slide.w, E.moving, E.after _ le_rfl ht]
  unfold Slide.Room
  rw [move, E.fixed]
  refine ⟨?_, A.other _ ht⟩
  intro eq
  have := A.simple ht (Nat.zero_le _) (Option.some.inj eq)
  omega

/-- Move the boundary across one face. The order at each end of the cut
is inherited from the original link. -/
theorem advance (start : 1 ≤ t) (ht : t < pos l) : A.Swept (t + 1) (D.advance (E.room ht)) := by
  let h := E.room ht
  have move : D.w = some (p (t + 1)) := by rw [Slide.w, E.moving, E.after _ le_rfl ht]
  refine ⟨(D.left_step h).trans move, (D.right_step h).trans E.fixed, ?_, ?_, ?_, ?_,
    E.transfer.trans (D.transfer h)⟩
  · intro z
    rw [D.right h, move, E.first, Option.some.injEq]
    constructor
    · rintro ((hz | ⟨i, hi, eq⟩) | hz)
      · exact .inl hz
      · exact .inr ⟨i, by omega, eq⟩
      exact .inr ⟨t + 1, le_rfl, hz.symm⟩
    rintro (hz | ⟨i, hi, eq⟩)
    · exact .inl (.inl hz)
    rcases hi.eq_or_lt with rfl | hlt
    · exact .inr eq.symm
    exact .inl (.inr ⟨i, by omega, eq⟩)
  · intro z
    rw [D.left h, E.moving, E.last, ne_eq, Option.some.injEq]
    constructor
    · rintro ⟨⟨he, prev⟩, last⟩
      refine ⟨he, fun i hi hi' => ?_⟩
      by_cases eq : i = t
      · subst i; exact Ne.symm last
      exact prev i hi (by omega)
    exact fun h => ⟨⟨h.1, fun i hi hi' => h.2 i hi (by omega)⟩, (h.2 _ start (by omega)).symm⟩
  · intro i hi
    by_cases eq : i = t
    · subst i
      have hh := (D.flip h).step_by
      rw [D.flip_b h, D.flip_a h, move] at hh
      rw [← E.moving]
      exact hh
    have old := (E.first (p i)).mpr (.inr ⟨i, by omega, rfl⟩)
    have h1 := (A.adj i (by omega)).ne.symm
    have h2 := (A.adj (i + 1) (by omega)).ne.symm
    exact (D.flip h).unchanged old (E.before _ (by omega))
      (by simp [Flip.cut, h1, h2]) (by simp [Flip.cut, h2])
  · intro i hi hl
    have h1 := (A.adj i hl.le).ne.symm
    have h2 := (A.adj (i + 1) hl).ne.symm
    have h3 : p (i + 1) ≠ p t := fun e => (by have := A.simple hl ht.le e; omega)
    exact (D.flip h).unchanged (E.suffix i (by omega) hl.le) (E.after _ (by omega) hl)
      (by simp [Flip.cut, h1, h2]) (by simp [Flip.cut, E.moving, h2, h3])

end Swept

include A in
theorem sweep (hl : 1 ≤ l) (start : 1 ≤ t) (stop : t ≤ pos l) :
    ∃ (B : SimpleGraph (Option V)) (D : Slide B (repeatAt f v) (some v) none), A.Swept t D := by
  induction t, start using Nat.le_induction with
  | base => exact A.begin_sweep hl
  | succ t ht ih =>
    obtain ⟨B, D, E⟩ := ih (by omega)
    exact ⟨_, _, E.advance ht stop⟩

end ChosenArc

end SimpleGraph.Contacts
