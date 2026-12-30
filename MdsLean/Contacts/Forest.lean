/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Basic

/-!
# Spanning trees and the pieces to contract

With one root per part these are the spanning trees in Lemma 2.1. With one root at
each retained vertex and one in each missed part they show how to contract the other
vertices. A strictly decreasing height rules out directed cycles.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

/-- A spanning forest oriented towards specified roots. Each non-root points
to an adjacent vertex of smaller height in its own part. -/
structure Forest (G : SimpleGraph V) (f : V → C) (R : Finset V) where
  up : V → V
  ht : V → ℕ
  same : ∀ v, f (up v) = f v
  root : ∀ v ∈ R, up v = v
  step : ∀ v ∉ R, G.Adj v (up v) ∧ ht (up v) < ht v

variable {G : SimpleGraph V} {f : V → C} {R : Finset V}

/-- A walk of length n to a root without leaving the part. -/
def ToRoot (G : SimpleGraph V) (f : V → C) (R : Finset V) : ℕ → V → Prop
  | 0, v => v ∈ R
  | n + 1, v => ∃ w, G.Adj v w ∧ f w = f v ∧ ToRoot G f R n w

/-- Each rooted part is exhausted by the successive growth steps. -/
lemma Parts.toRoot (P : Parts G f) (hr : ∀ c, ∃ v ∈ R, f v = c) (x : V) :
    ∃ n, ToRoot G f R n x := by
  obtain ⟨v, hv, he⟩ := hr (f x)
  apply P.propagate (p := fun y => ∃ n, ToRoot G f R n y) he ⟨0, hv⟩
  rintro u w h huw ⟨n, hn⟩
  exact ⟨n + 1, u, huw.symm, h, hn⟩

/-- Orient the edges by the stage at which a vertex first joins a piece. -/
theorem Parts.forest (P : Parts G f) (hr : ∀ c, ∃ v ∈ R, f v = c) :
    Nonempty (Forest G f R) := by
  let d := fun v => Nat.find (P.toRoot hr v)
  have pick : ∀ v, ∃ w, f w = f v ∧ (v ∈ R → w = v) ∧
      (v ∉ R → G.Adj v w ∧ d w < d v) := by
    intro v
    by_cases h : v ∈ R
    · exact ⟨v, rfl, fun _ => rfl, fun hn => False.elim (hn h)⟩
    have hw : ToRoot G f R (d v) v := Nat.find_spec (P.toRoot hr v)
    cases e : d v with
    | zero => rw [e] at hw; exact (h hw).elim
    | succ n =>
      rw [e] at hw
      obtain ⟨w, ha, he, hn⟩ := hw
      exact ⟨w, he, fun hh => (h hh).elim, fun _ =>
        ⟨ha, Nat.lt_succ_of_le (Nat.find_min' (P.toRoot hr w) hn)⟩⟩
  choose par hp using pick
  exact ⟨⟨par, d, fun v => (hp v).1, fun v => (hp v).2.1, fun v => (hp v).2.2⟩⟩

/-- An edge of the forest is indexed by its child. These are precisely the
indices of forest edges with both endpoints in A. -/
def Forest.inside (F : Forest G f R) (A : Finset V) : Finset V :=
  A.filter fun v => v ∉ R ∧ F.up v ∈ A

@[simp] lemma Forest.mem_inside (F : Forest G f R) {v : V} {A : Finset V} :
    v ∈ F.inside A ↔ v ∈ A ∧ v ∉ R ∧ F.up v ∈ A := by simp [Forest.inside]

/-- Every part seen in A contains a vertex with no parent edge in A.
Use minimum height in that part. This is the component count for a forest. -/
theorem Forest.labels_add_edges (F : Forest G f R) (A : Finset V) :
    (A.image f).card + (F.inside A).card ≤ A.card := by
  have sub : A.image f ⊆ (A \ F.inside A).image f := by
    intro c hc
    obtain ⟨v, hv, he⟩ := mem_image.mp hc
    obtain ⟨w, hw, hmin⟩ := exists_min_image (A.filter fun u => f u = c) F.ht
      ⟨v, mem_filter.mpr ⟨hv, he⟩⟩
    obtain ⟨hw, hwc⟩ := mem_filter.mp hw
    refine mem_image.mpr ⟨w, mem_sdiff.mpr ⟨hw, ?_⟩, hwc⟩
    intro hin
    obtain ⟨_, hwR, hpar⟩ := F.mem_inside.mp hin
    exact (F.step w hwR).2.not_ge
      (hmin _ (mem_filter.mpr ⟨hpar, (F.same w).trans hwc⟩))
  have hs : F.inside A ⊆ A := filter_subset _ _
  exact (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _).trans
    (card_sdiff_add_card_eq_card hs).le

variable [Fintype C]

/-- Representatives give exactly one root in each part. -/
theorem Parts.representatives (P : Parts G f) :
    ∃ R : Finset V, R.card = Fintype.card C ∧ ∀ c, ∃ v ∈ R, f v = c := by
  choose g hg using P.onto
  have hi : Function.Injective g := Function.LeftInverse.injective (f := g) (g := f) hg
  exact ⟨univ.image g, (card_image_of_injective _ hi).trans card_univ,
    fun c => ⟨g c, mem_image_of_mem g (mem_univ c), hg c⟩⟩

end SimpleGraph.Contacts
