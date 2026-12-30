/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.PathBlocks
import MdsLean.Contacts.RingCode

/-!
# The illustrated choice of marks and segments in Lemma 3.1

Complete the drawing to a triangulation with a second hub on the
other side of the rim. The link of v starts at u and continues with
x₁, x₂, x₃, x₄′, x₄, x₅, x₆, x₇, x₇′ in that order. The marked
representative of the fourth part comes after the unmarked one.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace SplitFigure

def rings : Fin 12 → List (Fin 12) :=
  (#v[
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    [0, 10, 11, 2], [0, 1, 11, 3], [0, 2, 11, 4], [0, 3, 11, 5],
    [0, 4, 11, 6], [0, 5, 11, 7], [0, 6, 11, 8], [0, 7, 11, 9],
    [0, 8, 11, 10], [0, 9, 11, 1],
    [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]] : Vector (List (Fin 12)) 12).get

theorem valid : RingCode.Valid rings := by decide +kernel

/-- Labels 0 and 9 belong to the two hubs. The rim meets eight parts. -/
def part : Fin 12 → Fin 10 :=
  (#v[0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 8, 9] : Vector (Fin 10) 12).get

theorem partition : Parts valid.graph part ∧ Paths valid.graph part := by
  have onto : ∀ c, ∃ i, part i = c := by decide +kernel
  have edge : ∀ i j, part i = part j → i = j ∨ j ∈ rings i := by decide +kernel
  constructor
  · refine parts_of_propagate onto ?_
    intro p i j h hi step
    rcases edge i j h with rfl | e
    · exact hi
    exact step i j h (valid.edge.mpr e) hi
  refine ⟨Fin.val, ?_⟩
  simp only [valid.edge]
  decide +kernel

def turn (a : ℕ) := (valid.sphere.next 0)^[a] (1 : Fin 12)

theorem tour : Wagner.Tour valid.sphere 0 (nbr valid.graph 0).card turn :=
  ⟨rfl, valid.edge.mpr (by decide +kernel), fun _ => (Function.iterate_succ_apply' _ _ _).symm⟩

theorem length : (nbr valid.graph 0).card = 10 := (valid.degree 0).trans rfl

/-- Indices start at 0 for u. The unmarked entries have indices 4 and 9. -/
def pos (j : ℕ) : ℕ := if j ≤ 3 then j else j + 1

theorem label (j : ℕ) (hj : j ≤ 7) : (part (turn (pos j))).val = j + 1 := by
  interval_cases j <;> decide +kernel

theorem chosen : MarkedLink valid.sphere part 0 turn pos 6 := by
  have last : pos (6 + 1) < (nbr valid.graph 0).card := by rw [length]; decide
  have arc : ChosenArc valid.sphere part 0 turn pos (6 + 1) := by
    refine ⟨rfl, ?_, ?_, fun i _ => tour.adj i, fun i _ => tour.next i,
      fun {_ _} hi hj => tour.inj (hi.trans_lt last) (hj.trans_lt last), ?_, ?_⟩
    · intro i j hi _
      unfold pos
      split_ifs <;> omega
    · intro j i hj hi e
      have := congrArg Fin.val e
      rw [label j hj, label i (by omega)] at this
      omega
    · have h : ∀ i ∈ rings 0, part i ≠ part 0 := by decide +kernel
      exact fun i _ => h _ (valid.edge.mp (tour.adj i))
    · have h : ∀ i ∈ rings 0, part i ≠ part 0 := by decide +kernel
      exact fun i hi e => (h i (valid.edge.mp hi) e).elim
  refine ⟨arc, tour, last, ?_⟩
  letI : DecidableEq (Fin 10) := fun c d => Classical.propDecidable (c = d)
  ext c
  rw [mem_image, mem_foreign]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨arc.other _ (arc.le (Nat.le_of_lt_succ (mem_range.mp hj)) le_rfl),
      _, tour.adj _, rfl⟩
  rintro ⟨_, i, hi, rfl⟩
  have lim : ∀ i ∈ rings 0, 1 ≤ (part i).val ∧ (part i).val ≤ 8 := by decide +kernel
  obtain ⟨lo, up⟩ := lim _ (valid.edge.mp hi)
  refine ⟨(part i).val - 1, mem_range.mpr (by omega), Fin.ext ?_⟩
  rw [label _ (by omega)]
  omega

theorem eight : k valid.graph part 0 = 8 := by
  letI : DecidableEq (Fin 10) := fun c d => Classical.propDecidable (c = d)
  unfold k
  rw [← chosen.labels, card_image_of_injOn, card_range]
  intro i hi j hj
  exact chosen.arc.distinct (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj))

/-- The three closed segments of the list in the figure. -/
def listed (i a : ℕ) : Prop :=
  (i = 0 ∧ 1 ≤ a ∧ a ≤ 3) ∨ (i = 1 ∧ 3 ≤ a ∧ a ≤ 6) ∨ (i = 2 ∧ 6 ≤ a ∧ a ≤ 9)

theorem segments (i : ℕ) (hi : i < 3) (a : ℕ) :
    GapGroups.segment pos 10 2 3 i a ↔ listed i a := by
  interval_cases i <;> simp [GapGroups.segment, pos, listed] <;> omega

/-- The contact labels along the three segments, including the part of u. -/
def labels (i : ℕ) : Finset (Fin 10) :=
  if i = 0 then {1, 2, 3, 4} else if i = 1 then {1, 4, 5, 6} else {1, 6, 7, 8}

theorem seen (i a : ℕ) (hi : i < 3) (ha : a < 10) (h : a = 0 ∨ listed i a) :
    part (turn a) ∈ labels i := by
  have all : ∀ i : Fin 3, ∀ a : Fin 10,
      a.val = 0 ∨ listed i.val a.val → part (turn a.val) ∈ labels i.val := by
    unfold listed
    decide +kernel
  exact all ⟨i, hi⟩ ⟨a, ha⟩ h

theorem groups : GapGroups 2 3 6 := ⟨by decide, by decide, rfl⟩

/-- In the replacement graph the two ends of the list and both
unmarked vertices are joined to the indicated path vertices. The
contact sets on the path have exactly the four given labels. -/
theorem drawing :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (g : W → Fin 10)
      (j : Fin 12 → W) (w : ℕ → W),
      Nonempty (Sphere G) ∧ Parts G g ∧ Paths G g ∧
      SegmentDrawing valid.sphere part 0 turn pos 2 3 6 G g j w ∧
      (∀ i < 3, ∀ a, 0 < a → a < 10 → (G.Adj (w i) (j (turn a)) ↔ listed i a)) ∧
      ∀ i < 3, foreign G g (w i) = labels i ∧ k G g (w i) = 4 := by
  obtain ⟨W, _, G, g, j, w, sphere, P, paths, R⟩ :=
    draw_segments chosen groups partition.1 partition.2
  have edges (i : ℕ) (hi : i < 3) (a : ℕ) (ha : 0 < a) (lt : a < 10) :
      G.Adj (w i) (j (turn a)) ↔ listed i a := by
    rw [R.segment i hi a ha (by rw [length]; exact lt), length, segments _ hi]
  refine ⟨W, inferInstance, G, g, j, w, sphere, P, paths, R, edges, ?_⟩
  intro i hi
  have lower := R.contacts chosen groups i hi
  have size : (labels i).card = 4 := by interval_cases i <;> decide +kernel
  have subset : foreign G g (w i) ⊆ labels i := by
    intro c hc
    obtain ⟨ne, z, hz, rfl⟩ := mem_foreign.mp hc
    rcases R.cover z with ⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (ne ((R.part b hb).trans (R.part i hi).symm)).elim
    rw [R.labels x]
    obtain ⟨a, ha, rfl⟩ := tour.cover (R.only i hi x hx hz).1
    rw [length] at ha
    apply seen i a hi ha
    by_cases zero : a = 0
    · exact .inl zero
    exact .inr ((edges i hi a (by omega) ha).mp hz)
  have exactSet := eq_of_subset_of_card_le subset (size.le.trans lower)
  exact ⟨exactSet, by rw [k, exactSet, size]⟩

end SplitFigure

end SimpleGraph.Contacts
