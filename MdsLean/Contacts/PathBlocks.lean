/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Segments
import MdsLean.Contacts.MinorPlane

/-!
# Lemma 3.1. Replace the vertices of the triangulation in turn

For each original vertex not yet processed, its part is still a singleton
and its contacts are unchanged. Each processed part already contains the
required number of vertices with at least r contacts. The common neighbor
u and the marks on the segment of each path vertex certify its
contacts.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {S : Sphere T}
  {f : V → C} {v : V} {p : ℕ → V} {pos : ℕ → ℕ} {s n r d : ℕ}
  {G : SimpleGraph W} {g : W → C} {j : V → W} {w : ℕ → W}

namespace SegmentDrawing

variable (R : SegmentDrawing S f v p pos s n d G g j w)
include R

/-- The contact with the part containing u is common to the path.
Consecutive vertices also share the contact at their common boundary.
These contacts are different even when several neighbors on the list
belong to the same part. -/
theorem shared_contacts (M : MarkedLink S f v p pos d) (D : GapGroups s n d) :
    (∀ i < n, f (p (pos 0)) ∈ foreign G g (w i)) ∧
    ∀ i, i + 1 < n →
      let b := f (p (pos ((i + 1) * s + 1)))
      b ≠ f (p (pos 0)) ∧ b ∈ foreign G g (w i) ∧ b ∈ foreign G g (w (i + 1)) := by
  constructor
  · intro i hi
    rw [M.arc.zero]
    exact mem_foreign.mpr ⟨by rw [R.part i hi]; exact M.arc.other _ (Nat.zero_le _),
      _, R.fixed i hi, R.labels _⟩
  intro i hi
  have cap : (i + 1) * s + 1 ≤ d + 1 :=
    Nat.add_le_add_right ((Nat.mul_le_mul_right s hi.le).trans D.room) 1
  have pos' := M.arc.mono (Nat.zero_lt_succ _) cap
  rw [M.arc.zero] at pos'
  have nz := M.arc.other _ (M.arc.le cap le_rfl)
  have both := (R.meeting i hi _ pos' ((M.arc.le cap le_rfl).trans_lt M.last)).mpr rfl
  refine ⟨fun h => (Nat.succ_ne_zero _) (M.arc.distinct cap (Nat.zero_le _) h),
    mem_foreign.mpr ⟨?_, _, both.1, R.labels _⟩, mem_foreign.mpr ⟨?_, _, both.2, R.labels _⟩⟩
  · rwa [R.part i (by omega)]
  rwa [R.part (i + 1) hi]

/-- Each segment has at least s gaps, hence at least s + 1 marked
neighbors. They and u all lie in different parts. -/
theorem contacts (M : MarkedLink S f v p pos d) (D : GapGroups s n d) (i : ℕ) (hi : i < n) :
    s + 2 ≤ k G g (w i) := by
  let I := insert 0 (GapGroups.marks s n d i)
  have size : s + 2 ≤ I.card := by
    have nonzero : 0 ∉ GapGroups.marks s n d i :=
      fun h => (Nat.lt_irrefl 0) (D.indices hi h).1
    rw [show I = insert 0 (GapGroups.marks s n d i) from rfl, card_insert_of_notMem nonzero]
    exact Nat.add_le_add_right (D.mark_count hi) 1
  have limit (a) (ha : a ∈ I) : a ≤ d + 1 := by
    rcases mem_insert.mp ha with rfl | ha
    · omega
    exact (D.indices hi ha).2
  have shared := R.shared_contacts M D
  refine size.trans (card_le_card_of_injOn (fun a => f (p (pos a))) ?_ ?_)
  · intro a ha
    rcases mem_insert.mp ha with rfl | edge
    · exact shared.1 i hi
    have belongs := D.on_segment M hi edge
    have joined := (R.segment i hi _ belongs.1 belongs.2.1).mpr belongs
    refine mem_foreign.mpr ⟨?_, _, joined, R.labels _⟩
    rw [R.part i hi]
    exact M.arc.other _ (M.arc.le (limit a ha) le_rfl)
  exact fun a ha b hb => M.arc.distinct (limit a ha) (limit b hb)

/-- The new path alone supplies all n required vertices in this part. -/
theorem enough (M : MarkedLink S f v p pos d) (D : GapGroups s n d) (hr : r = s + 2) :
    n ≤ ((heavy G g r).filter fun z => g z = f v).card := by
  refine (card_range n).symm.le.trans (card_le_card_of_injOn w ?_ ?_)
  · intro i hi
    exact mem_filter.mpr ⟨mem_heavy.mpr (hr ▸ R.contacts M D i (mem_range.mp hi)),
      R.part i (mem_range.mp hi)⟩
  exact fun i hi k hk => R.distinct i (mem_range.mp hi) k (mem_range.mp hk)

end SegmentDrawing

namespace PathReplacement

variable (R : PathReplacement T f v p pos s n G g j w)
include R

/-- Vertices of any other part keep the same set of contacts. -/
theorem other_count (r : ℕ) {c : C} (hc : c ≠ f v) :
    ((heavy T f r).filter fun x => f x = c).card ≤ ((heavy G g r).filter fun z => g z = c).card := by
  refine card_le_card_of_injOn j ?_ R.inj.injOn
  intro x hx
  obtain ⟨h, e⟩ := mem_filter.mp hx
  have ne : x ≠ v := fun eq => hc (e.symm.trans (congrArg f eq))
  have same : k G g (j x) = k T f x := congrArg card (R.unchanged x ne)
  exact mem_filter.mpr ⟨mem_heavy.mpr (same.symm ▸ mem_heavy.mp h), (R.labels x).trans e⟩

end PathReplacement

/-- An original vertex still waiting for its turn. -/
def Waiting (T : SimpleGraph V) (f : V → C) (c : C) (r n : ℕ) : Prop :=
  ∃ x, f x = c ∧ (∀ y, f y = f x → y = x) ∧ n = (k T f x - 2) / (r - 2)

theorem PathReplacement.waiting (R : PathReplacement T f v p pos s n G g j w)
    {c : C} {d : ℕ} (hc : c ≠ f v) (before : Waiting T f c r d) : Waiting G g c r d := by
  obtain ⟨x, e, single, size⟩ := before
  have ne : x ≠ v := fun eq => hc (e.symm.trans (congrArg f eq))
  refine ⟨j x, (R.labels x).trans e, ?_, size.trans ?_⟩
  · intro z hz
    rcases R.cover z with ⟨i, hi, rfl⟩ | ⟨y, _, rfl⟩
    · exact (hc (e.symm.trans ((R.labels x).symm.trans (hz.symm.trans (R.part i hi))))).elim
    exact congrArg j (single _ ((R.labels y).symm.trans (hz.trans (R.labels x))))
  rw [show k G g (j x) = k T f x from congrArg card (R.unchanged x ne)]

/-- Process the original vertices one by one. The number d c is computed
from the original degree, before any replacement is made. -/
theorem replace_in_turn (hr : 3 ≤ r) (d : C → ℕ) (todo : Finset C)
    (S : Sphere T) (P : Parts T f) (pT : Paths T f)
    (waiting : ∀ c ∈ todo, Waiting T f c r (d c))
    (done : ∀ c ∉ todo, d c ≤ ((heavy T f r).filter fun z => f z = c).card) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (g : W → C),
      Nonempty (Sphere G) ∧ Parts G g ∧ Paths G g ∧
        ∀ c, d c ≤ ((heavy G g r).filter fun z => g z = c).card := by
  induction todo using Finset.induction_on generalizing V with
  | empty =>
    exact ⟨V, inferInstance, T, f, ⟨S⟩, P, pT, fun c => done c (notMem_empty c)⟩
  | @insert c U hc ih =>
    obtain ⟨v, e, single, size⟩ := waiting c (mem_insert_self _ _)
    subst c
    have pending (b) (hb : b ∈ U) := waiting b (mem_insert_of_mem hb)
    by_cases zero : d (f v) = 0
    · refine ih S P pT pending ?_
      intro b hb
      by_cases eq : b = f v
      · rw [eq, zero]; omega
      exact done b (by simp [eq, hb])
    have large : r ≤ k T f v := by
      by_contra! h
      exact zero (size.trans (Nat.div_eq_of_lt (by omega)))
    by_cases one : d (f v) = 1
    · refine ih S P pT pending ?_
      intro b hb
      by_cases eq : b = f v
      · rw [eq, one]
        exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_heavy.mpr large, rfl⟩⟩
      exact done b (by simp [eq, hb])
    obtain ⟨p, pos, M⟩ := mark_all S single (Nat.sub_add_cancel (show 2 ≤ k T f v by omega))
    have D : GapGroups (r - 2) (d (f v)) (k T f v - 2) := ⟨by omega, by omega, size⟩
    obtain ⟨W, _, G, g, j, w, ⟨S'⟩, P', paths, R⟩ := draw_segments M D P pT
    have enough : d (f v) ≤ ((heavy G g r).filter fun z => g z = f v).card :=
      R.enough M D (by omega)
    refine ih S' P' paths ?_ ?_
    · intro b hb
      exact R.toPathReplacement.waiting (fun he => hc (he ▸ hb)) (pending b hb)
    intro b hb
    by_cases eq : b = f v
    · subst b
      exact enough
    exact (done b (by simp [eq, hb])).trans (R.toPathReplacement.other_count r eq)

/-- After the last replacement, add the numbers obtained in the individual parts. -/
theorem sum_parts [Fintype C] (G : SimpleGraph W) (g : W → C) (d : C → ℕ)
    (high : ∀ c, d c ≤ ((heavy G g r).filter fun z => g z = c).card) :
    ∑ c, d c ≤ (heavy G g r).card := by
  have h := sum_le_sum (s := univ) fun c _ => high c
  have count := sum_fiberwise (heavy G g r) g (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at count
  exact h.trans_eq count

/-- Lemma 3.1. Start with the singleton partition, where contacts are degrees. -/
theorem split_vertices {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T) {r : ℕ}
    (hr : 3 ≤ r) : ∃ (W C : Type) (_ : Fintype W) (_ : Fintype C) (G : SimpleGraph W) (f : W → C),
      G.IsPlanar ∧ Parts G f ∧ Paths G f ∧ Fintype.card C = Fintype.card V ∧
        ∑ v, ((nbr T v).card - 2) / (r - 2) ≤ (univ.filter fun x => r ≤ k G f x).card := by
  let d := fun v => ((nbr T v).card - 2) / (r - 2)
  have waiting (c) (_ : c ∈ (univ : Finset V)) : Waiting T id c r (d c) :=
    ⟨c, rfl, fun _ e => e, by rw [k_id]⟩
  obtain ⟨W, _, G, f, ⟨draw⟩, parts, paths, high⟩ :=
    replace_in_turn hr d univ S (singleton_parts T) (singleton_paths T) waiting
      (fun c h => (h (mem_univ c)).elim)
  have count := sum_parts G f d high
  exact ⟨W, V, inferInstance, inferInstance, G, f, draw.plane.isPlanar, parts, paths, rfl, count⟩

end SimpleGraph.Contacts
