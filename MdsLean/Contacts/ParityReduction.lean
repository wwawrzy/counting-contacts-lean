/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.StepLink

/-!
# Lemma 3.5. A triangulation of the sphere on q vertices

Paths passing through a deleted vertex can follow its neighbour cycle instead.
The surviving rotation has one orbit at each vertex and triangular faces.
The degree calculation gives Euler characteristic two. No planar drawing
theorem or Grünbaum–Motzkin theorem is used in this surgery.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {s : ℕ}

theorem ThreeSix.size (h : ThreeSix T s) : Fintype.card V = s + 4 := by
  obtain ⟨A, ha, hc, _, _⟩ := h
  exact (card_add_card_compl A).symm.trans (congrArg₂ Nat.add ha hc)

theorem ThreeSix.sum (h : ThreeSix T s) :
    (∑ x, (nbr T x).card) + 12 = 6 * Fintype.card V := by
  obtain ⟨A, _, hc, h6, h3⟩ := h
  have hh := sum_congr (s₁ := A) rfl h6
  have hl := sum_congr (s₁ := Aᶜ) rfl fun x hx => h3 x (mem_compl.mp hx)
  rw [← sum_add_sum_compl A, hh, hl, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    ← card_add_card_compl A, hc]
  omega

variable {f : V → C} {X : Finset V}

namespace FourFaces

variable (E : FourFaces T f X)

/-- At a deleted vertex, reachability of one neighbour implies reachability
of every neighbour by walking round its link. -/
theorem round_deleted (i : live T X) {y x : V} (hy : y ∈ quads T X)
    (hx : T.Adj y x) (lx : x ∈ live T X) (hr : E.result.Reachable i ⟨x, lx⟩)
    (z : V) (hz : T.Adj y z) : ∃ lz : z ∈ live T X, E.result.Reachable i ⟨z, lz⟩ := by
  let p := fun w => ∃ hw : w ∈ live T X, E.result.Reachable i ⟨w, hw⟩
  apply E.S.around y p hx hz ⟨lx, hr⟩
  rintro w hw ⟨lw, hrw⟩
  have ln : E.S.next y w ∈ live T X :=
    mem_live (E.link_in_X (mem_quads.mp hy).1 (E.S.first hw))
  have he : E.result.Adj ⟨w, lw⟩ ⟨E.S.next y w, ln⟩ := Or.inl (E.S.second hw)
  exact ⟨ln, hrw.trans he.reachable⟩

theorem result_connected : E.result.Preconnected := by
  intro i j
  let p := fun x => ∃ hx : x ∈ live T X, E.result.Reachable i ⟨x, hx⟩
  let q := fun x => (x ∈ live T X → p x) ∧ (x ∈ quads T X → ∀ v, T.Adj x v → p v)
  have aux : ∀ x, T.Reachable i.val x → q x := by
    intro x h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨fun _ => ⟨i.property, Reachable.rfl⟩, fun h => (val_live h).elim⟩
    | @tail x y _ he ih =>
      constructor
      · intro ly
        by_cases hx : x ∈ quads T X
        · exact ih.2 hx _ he
        · obtain ⟨lx, hr⟩ := ih.1 (mem_compl.mpr hx)
          have hxy : E.result.Adj ⟨x, lx⟩ ⟨y, ly⟩ := Or.inl he
          exact ⟨ly, hr.trans hxy.reachable⟩
      · intro hy
        obtain ⟨lx, hr⟩ := ih.1 (mem_live (E.link_in_X (mem_quads.mp hy).1 he.symm))
        exact E.round_deleted i hy he.symm lx hr
  exact ((aux _ (E.S.connected i.val j.val)).1 j.property).choose_spec

/-- The actual new embedding. -/
def resultSphere : Sphere E.result where
  next := E.turn
  first := E.turn_first
  second := E.turn_second
  face := E.turn_face
  around := E.turn_around
  connected := E.result_connected
  size := E.result_size

/-- Identify the surviving copy of X. -/
theorem kept_count (T : SimpleGraph V) (X : Finset V) :
    (univ.filter fun v : live T X => v.val ∈ X).card = X.card := by
  refine card_bij (fun v _ => v.val) ?_ ?_ ?_
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ he => Subtype.ext he
  exact fun x hx => ⟨⟨x, mem_live hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

end FourFaces

/-- Existence statement for the classical (3,6)-triangulation problem. -/
def HasThreeSix (s : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W), Nonempty (Sphere U) ∧ ThreeSix U s

end SimpleGraph.Contacts
