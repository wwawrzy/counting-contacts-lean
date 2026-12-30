/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Examples
import MdsLean.Contacts.SamePart

/-!
# Endpoints of the paths representing parts

Splitting a vertex attaches a new vertex of the same label to an endpoint.
A monotone numbering of that path can be reversed if necessary. Only
edges between different labels may subsequently change.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {G H : SimpleGraph V} {f : V → C} {x y : V}

/-- An isolated vertex of its part or one of its two ends. -/
def PathEnd (G : SimpleGraph V) (f : V → C) (x : V) : Prop :=
  ∀ i j, G.Adj x i → G.Adj x j → f i = f x → f j = f x → i = j

/-- Two graphs agree on edges within every part. -/
def WithinEq (G H : SimpleGraph V) (f : V → C) : Prop :=
  ∀ i j, f i = f j → (G.Adj i j ↔ H.Adj i j)

theorem WithinEq.trans {T : SimpleGraph V} (h : WithinEq G H f) (h' : WithinEq H T f) :
    WithinEq G T f := fun i j he => (h i j he).trans (h' i j he)

theorem WithinEq.parts (h : WithinEq G H f) (P : Parts G f) : Parts H f := by
  apply parts_of_propagate P.onto
  intro p i j e hp hs
  exact P.propagate e hp (fun u v he ha => hs u v he ((h _ _ he).mp ha))

theorem WithinEq.paths (h : WithinEq G H f) (P : Paths G f) : Paths H f := by
  obtain ⟨r, hr⟩ := P
  exact ⟨r, fun i j he => ⟨(hr i j he).1, (h i j he).symm.trans (hr i j he).2⟩⟩

theorem WithinEq.endpoint (h : WithinEq G H f) (e : PathEnd G f x) : PathEnd H f x :=
  fun i j hi hj ei ej => e _ _ ((h x i ei.symm).mpr hi) ((h x j ej.symm).mpr hj) ei ej

theorem singleton_end (G : SimpleGraph V) (x : V) : PathEnd G id x :=
  fun _ _ he _ e _ => (he.ne (Eq.symm e)).elim

/-- All other positions in this fibre are on the same side of an endpoint. -/
theorem PathEnd.extreme (e : PathEnd G f x) (P : Parts G f) {r : V → ℕ}
    (hr : ∀ i j, f i = f j →
      (r i = r j → i = j) ∧ (G.Adj i j ↔ r i + 1 = r j ∨ r j + 1 = r i)) :
    (∀ i, f i = f x → r x ≤ r i) ∨ (∀ i, f i = f x → r i ≤ r x) := by
  by_cases h : ∃ v, G.Adj x v ∧ f v = f x ∧ r x < r v
  · obtain ⟨a, ha, he, hl⟩ := h
    left
    intro i hi
    let p := fun w => f w = f x ∧ r x ≤ r w
    have H : p i := by
      refine P.propagate (p := p) hi.symm ⟨rfl, le_rfl⟩ ?_
      rintro u v huv hadj ⟨hu, hr'⟩
      have hv := huv.symm.trans hu
      refine ⟨hv, ?_⟩
      have hstep := (hr u v huv).2.mp hadj
      by_cases hw : r x = r u
      · have hx := (hr x u hu.symm).1 hw
        subst u
        rw [← e a v ha hadj he hv]
        exact hl.le
      · omega
    exact H.2
  · right
    intro i hi
    let p := fun w => f w = f x ∧ r w ≤ r x
    have H : p i := by
      refine P.propagate (p := p) hi.symm ⟨rfl, le_rfl⟩ ?_
      rintro u v huv hadj ⟨hu, hr'⟩
      have hv := huv.symm.trans hu
      refine ⟨hv, ?_⟩
      have hstep := (hr u v huv).2.mp hadj
      by_cases hw : r x = r u
      · have hx := (hr x u hu.symm).1 hw
        subst u
        exact le_of_not_gt fun hlt => h ⟨v,hadj,hv,hlt⟩
      · omega
    exact H.2

/-- Re-centre the numbering at the chosen endpoint. -/
theorem PathEnd.numbering (e : PathEnd G f x) (P : Parts G f) (p : Paths G f) :
    ∃ r : V → ℕ, r x = 0 ∧ ∀ i j, f i = f j →
      (r i = r j → i = j) ∧ (G.Adj i j ↔ r i + 1 = r j ∨ r j + 1 = r i) := by
  obtain ⟨r,hr⟩ := p
  let d := fun v => if f v = f x then (r v - r x) + (r x - r v) else r v
  refine ⟨d, by simp [d], ?_⟩
  intro i j he
  obtain ⟨hi,hj⟩ := hr i j he
  by_cases h : f i = f x
  · have hh : f j = f x := he.symm.trans h
    simp only [d, if_pos h, if_pos hh, hj]
    rcases e.extreme P hr with low | high
    · have h1 := low i h
      have h2 := low j hh
      exact ⟨fun h => hi (by omega), by omega⟩
    · have h1 := high i h
      have h2 := high j hh
      exact ⟨fun h => hi (by omega), by omega⟩
  · have hh : f j ≠ f x := fun h' => h (he.trans h')
    simpa only [d, if_neg h, if_neg hh] using hr i j he

/-- The extra vertex is attached to x and to no other vertex of its part. -/
theorem PathEnd.extend {A : Finset V} (e : PathEnd G f x) (P : Parts G f) (p : Paths G f)
    (hx : x ∈ A) (ha : ∀ i ∈ A, f i = f x → i = x) :
    Paths (fan G A) (repeatAt f x) := by
  obtain ⟨r,hx0,hr⟩ := e.numbering P p
  let d : Option V → ℕ := fun o => o.elim 0 (fun i => r i + 1)
  have link (i : V) (hi : f i = f x) : i ∈ A ↔ r i = 0 := by
    refine ⟨fun h => (congrArg r (ha i h hi)).trans hx0, ?_⟩
    intro h
    rwa [(hr i x hi).1 (h.trans hx0.symm)]
  refine ⟨d, ?_⟩
  rintro (_|i) (_|j) he
  · simp [d]
  · simp [d, link j he.symm]
  · simp [d, link i he]
  · obtain ⟨hin,hiff⟩ := hr i j he
    change (r i + 1 = r j + 1 → some i = some j) ∧
      (G.Adj i j ↔ r i + 1 + 1 = r j + 1 ∨ r j + 1 + 1 = r i + 1)
    exact ⟨fun h => congrArg some (hin (by omega)), by rw [hiff]; omega⟩

theorem fan_endpoint {A : Finset V} (ha : ∀ i ∈ A, f i = f x → i = x) :
    PathEnd (fan G A) (repeatAt f x) none := by
  rintro (_|i) (_|j) hi hj ei ej
  · rfl
  · exact (show False from hi).elim
  · exact (show False from hj).elim
  · exact congrArg some ((ha i hi ei).trans (ha j hj ej).symm)

theorem PathEnd.preserve {A : Finset V} (ha : ∀ i ∈ A, f i = f x → i = x)
    (e : PathEnd G f y) (hn : y ≠ x) :
    PathEnd (fan G A) (repeatAt f x) (some y) := by
  rintro (_|i) (_|j) hi hj ei ej
  · rfl
  · exact (hn (ha y hi ei.symm)).elim
  · exact (hn (ha y hj ej.symm)).elim
  · exact congrArg some (e i j hi hj ei ej)

end SimpleGraph.Contacts
