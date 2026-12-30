/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Forest

/-!
# Theorem 1.2. Contracting connected pieces

Follow parent edges to partition each original part into trees, one at each
retained vertex. Form the simple quotient by those pieces. No loop survives,
and adjacency records existence of an edge, not its multiplicity.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {G : SimpleGraph V} {f : V → C} {R : Finset V}

/-- A useful test for connectedness of all the fibres. -/
theorem parts_of_propagate (h : Function.Surjective f)
    (hprop : ∀ (p : V → Prop) (x y : V), f x = f y → p x →
      (∀ u v, f u = f v → G.Adj u v → p u → p v) → p y) : Parts G f := by
  refine ⟨h, ?_⟩
  intro c x y
  let s : Set V := {z | f z = c}
  let p := fun z => ∃ hz : z ∈ s, (G.induce s).Reachable x ⟨z, hz⟩
  have hxy : f x = f y := (show f x = c from x.property).trans (show f y = c from y.property).symm
  have hy : p y := by
    refine hprop p x y hxy ⟨x.property, Reachable.rfl⟩ ?_
    rintro u v huv hadj ⟨hu, hr⟩
    have hv : v ∈ s := huv.symm.trans hu
    exact ⟨hv, hr.trans (show (G.induce s).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj).reachable⟩
  exact hy.choose_spec

/-- Root of a vertex in the growing forest, as an element of the root set. -/
def Forest.rep (F : Forest G f R) (x : V) : R :=
  if h : x ∈ R then ⟨x, h⟩ else F.rep (F.up x)
termination_by F.ht x
decreasing_by exact (F.step x h).2

@[simp] theorem Forest.rep_root (F : Forest G f R) (x : R) : F.rep x.val = x := by
  rw [Forest.rep, dif_pos x.property]

theorem Forest.rep_up (F : Forest G f R) (x : V) : F.rep (F.up x) = F.rep x := by
  by_cases hx : x ∈ R
  · rw [F.root x hx]
  · exact (show F.rep x = F.rep (F.up x) by rw [Forest.rep, dif_neg hx]).symm

/-- Labels are unchanged on contraction. -/
theorem Forest.rep_label (F : Forest G f R) (x : V) : f (F.rep x).val = f x := by
  induction x using WellFounded.induction (measure F.ht).wf with
  | h x ih =>
    by_cases hx : x ∈ R
    · exact congrArg (fun r : R => f r.val) (F.rep_root ⟨x, hx⟩)
    · rw [← F.rep_up x, ih (F.up x) (F.step x hx).2, F.same]

/-- Every vertex belongs to the same connected piece as its root. -/
lemma Forest.climb (F : Forest G f R) {p : V → Prop}
    (step : ∀ u v, F.rep u = F.rep v → G.Adj u v → p u → p v)
    (x : V) : p x ↔ p (F.rep x).val := by
  induction x using WellFounded.induction (measure F.ht).wf with
  | h x ih =>
    by_cases hx : x ∈ R
    · rw [show (F.rep x).val = x from congrArg Subtype.val (F.rep_root ⟨x, hx⟩)]
    · obtain ⟨he, hlt⟩ := F.step x hx
      have hh := ih (F.up x) hlt
      rw [F.rep_up] at hh
      exact Iff.trans ⟨step x _ (F.rep_up x).symm he, step _ x (F.rep_up x) he.symm⟩ hh

theorem Forest.pieces (F : Forest G f R) : Parts G F.rep := by
  refine parts_of_propagate (fun r => ⟨r.val, F.rep_root r⟩) ?_
  intro p x y hxy hx hstep
  apply (F.climb hstep y).mpr
  rw [← hxy]
  exact (F.climb hstep x).mp hx

variable {W : Type*}

/-- Simple quotient. Each edge between two distinct pieces survives. -/
def shrink (G : SimpleGraph V) (π : V → W) : SimpleGraph W where
  Adj a b := a ≠ b ∧ ∃ x y, π x = a ∧ π y = b ∧ G.Adj x y
  symm := by
    rintro a b ⟨hne, x, y, hx, hy, he⟩
    exact ⟨hne.symm, y, x, hy, hx, he.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity descends because a step either stays in one piece or gives
an edge between pieces. -/
theorem Parts.shrink {π : V → W} {g : W → C} (P : Parts G f)
    (hπ : Function.Surjective π) (hg : ∀ x, g (π x) = f x) :
    Parts (Contacts.shrink G π) g := by
  apply parts_of_propagate
  · intro c
    obtain ⟨x, hx⟩ := P.onto c
    exact ⟨π x, (hg x).trans hx⟩
  intro p a b hab ha step
  obtain ⟨x, rfl⟩ := hπ a
  obtain ⟨y, rfl⟩ := hπ b
  rw [hg, hg] at hab
  refine P.propagate (p := fun v => p (π v)) hab ha ?_
  intro u v huv he hu
  by_cases e : π u = π v
  · exact e ▸ hu
  · exact step _ _ ((hg u).trans (huv.trans (hg v).symm)) ⟨e, u, v, rfl, rfl, he⟩ hu

/-- No contact disappears in the simple quotient. -/
theorem foreign_shrink [Fintype V] [Fintype W] {π : V → W} {g : W → C}
    (hg : ∀ x, g (π x) = f x) (G : SimpleGraph V) (x : V) :
    foreign G f x ⊆ foreign (shrink G π) g (π x) := by
  intro c hc
  obtain ⟨hne, y, he, hy⟩ := mem_foreign.mp hc
  have hn : c ≠ g (π x) := by rwa [hg]
  have hc' : g (π y) = c := (hg y).trans hy
  have hxy : π x ≠ π y := fun eq => hn (eq.symm ▸ hc'.symm)
  exact mem_foreign.mpr ⟨hn, π y, ⟨hxy, x, y, rfl, rfl, he⟩, hc'⟩

/-- Outside X every part is a singleton. -/
def Separate (f : V → C) (X : Finset V) : Prop :=
  ∀ y ∉ X, ∀ z, f y = f z → y = z

/-- Choice of roots in Theorem 1.2. In a part already meeting X take exactly
its retained vertices, and otherwise take one arbitrary representative. -/
theorem Parts.choose_roots [Fintype C] (P : Parts G f) (X : Finset V) :
    ∃ R : Finset V, X ⊆ R ∧ (∀ c, ∃ v ∈ R, f v = c) ∧
      ∀ y ∈ R, y ∉ X → ∀ z ∈ R, f y = f z → y = z := by
  choose g hg using P.onto
  let M := univ \ X.image f
  refine ⟨X ∪ M.image g, subset_union_left, ?_, ?_⟩
  · intro c
    by_cases hc : c ∈ X.image f
    · obtain ⟨v, hv, he⟩ := mem_image.mp hc
      exact ⟨v, mem_union_left _ hv, he⟩
    · exact ⟨g c, mem_union_right _ (mem_image_of_mem g (mem_sdiff.mpr ⟨mem_univ _, hc⟩)), hg c⟩
  · intro y hy hn z hz he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ((mem_union.mp hy).resolve_left hn)
    rw [hg] at he
    rcases mem_union.mp hz with hz | hz
    · exact ((mem_sdiff.mp hc).2 (mem_image.mpr ⟨z, hz, he.symm⟩)).elim
    · obtain ⟨d, _, rfl⟩ := mem_image.mp hz
      rw [hg] at he
      exact congrArg g he

/-- Contracted vertex set, with the original labels read at its roots. -/
theorem contract [Fintype V] [Fintype C] (P : Parts G f) (X : Finset V) :
    ∃ (R : Finset V) (π : V → R) (g : R → C), Parts G π ∧
      (∀ v, g (π v) = f v) ∧ Parts (shrink G π) g ∧
      Separate g (X.image π) ∧ Set.InjOn π X ∧
      (∑ x ∈ X, k G f x) ≤ ∑ u ∈ X.image π, k (shrink G π) g u := by
  obtain ⟨R, hx, hr, hs⟩ := P.choose_roots X
  obtain ⟨F⟩ := P.forest hr
  have fix (x) (h : x ∈ X) : (F.rep x).val = x :=
    congrArg Subtype.val (F.rep_root ⟨x, hx h⟩)
  have hi : Set.InjOn F.rep X := by
    intro x h y hy e
    exact (fix x h).symm.trans ((congrArg Subtype.val e).trans (fix y hy))
  let g := fun r : R => f r.val
  refine ⟨R, F.rep, g, F.pieces, F.rep_label, P.shrink F.pieces.onto F.rep_label, ?_, hi, ?_⟩
  · intro y hy z he
    have hn : y.val ∉ X := fun h => hy (mem_image.mpr ⟨_, h, F.rep_root y⟩)
    exact Subtype.ext (hs _ y.property hn _ z.property he)
  · rw [sum_image hi]
    exact sum_le_sum fun x _ => card_le_card (foreign_shrink (g := g) F.rep_label G x)

end SimpleGraph.Contacts
