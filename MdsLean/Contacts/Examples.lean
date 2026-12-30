/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Triangle

/-!
# Witnesses for high contact numbers

Singleton examples are compared to arbitrary connected partitions. For
path examples we exhibit an injective integer position on each fibre
with adjacency exactly at distance one. Connectivity of Parts then makes
each fibre an interval. An example only needs the lower bound.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {G : SimpleGraph V} {f : V → C} {r q b : ℕ}

/-- A position along each part, with no chords or repeated positions. -/
def Paths (G : SimpleGraph V) (f : V → C) : Prop :=
  ∃ rank : V → ℕ, ∀ i j, f i = f j →
    (rank i = rank j → i = j) ∧ (G.Adj i j ↔ rank i + 1 = rank j ∨ rank j + 1 = rank i)

omit [Fintype V] in
theorem singleton_paths (G : SimpleGraph V) : Paths G id := by
  refine ⟨fun _ => 0, ?_⟩
  intro i j h
  change i = j at h
  subst j
  simp

/-- All feasible numbers of vertices with at least r contacts. -/
def counts (r q : ℕ) : Set ℕ :=
  {b | ∃ (W D : Type) (_ : Fintype W) (_ : Fintype D) (G : SimpleGraph W) (f : W → D),
    Plane G ∧ Parts G f ∧ Fintype.card D = q ∧ (heavy G f r).card = b}

/-- A singleton example giving at least b vertices of degree at least r. -/
def SingleHigh (r q b : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    Plane G ∧ Fintype.card W = q ∧ b ≤ (heavy G id r).card

/-- An example in which every part induces a path. -/
def PathHigh (r q b : ℕ) : Prop :=
  ∃ (W D : Type) (_ : Fintype W) (_ : Fintype D) (G : SimpleGraph W) (f : W → D),
    Plane G ∧ Parts G f ∧ Paths G f ∧ Fintype.card D = q ∧ b ≤ (heavy G f r).card

theorem SingleHigh.paths (h : SingleHigh r q b) : PathHigh r q b := by
  obtain ⟨W, _, G, H, hc, hh⟩ := h
  exact ⟨W, W, inferInstance, inferInstance, G, id, H, singleton_parts G, singleton_paths G, hc, hh⟩

theorem SingleHigh.le (h : SingleHigh r q b) : b ≤ q := by
  obtain ⟨W, _, G, _, rfl, hh⟩ := h
  exact hh.trans (card_le_univ _)

theorem PathHigh.maximum (h : PathHigh r q b) (hu : b ∈ upperBounds (counts r q)) :
    IsGreatest (counts r q) b := by
  obtain ⟨W, D, _, _, G, f, H, P, _, hc, hh⟩ := h
  have hm : (heavy G f r).card ∈ counts r q :=
    ⟨W, D, inferInstance, inferInstance, G, f, H, P, hc, rfl⟩
  exact ⟨(le_antisymm (hu hm) hh) ▸ hm, hu⟩

theorem zero_example (r q : ℕ) : SingleHigh r q 0 := by
  by_cases h : 3 ≤ q
  · obtain ⟨W, _, G, A, hc, _, _⟩ := stacked h
    exact ⟨W, inferInstance, G, A.S.plane, hc, Nat.zero_le _⟩
  · exact ⟨Fin q, inferInstance, ⊥, fun hn => (h (by simpa using hn)).elim, Fintype.card_fin _,
      Nat.zero_le _⟩

theorem heavy_card_of_subset {X : Finset V} (h : ∀ i ∈ X, r ≤ k G f i) :
    X.card ≤ (heavy G f r).card :=
  card_le_card fun i hi => mem_heavy.mpr (h i hi)

theorem heavy_fan (G : SimpleGraph V) (A : Finset V) (r : ℕ) :
    (heavy G id r).card ≤ (heavy (fan G A) id r).card := by
  rw [← card_image_of_injective (heavy G id r) (Option.some_injective V)]
  apply heavy_card_of_subset
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hh := mem_heavy.mp hj
  rw [k_id] at hh
  rw [k_id, fan_old_card]
  exact hh.trans (Nat.le_add_right _ _)

/-- A further singleton may be inserted in an arbitrary face. -/
theorem SingleHigh.next (h : SingleHigh r q b) (hq : 3 ≤ q) : SingleHigh r (q+1) b := by
  obtain ⟨W, _, G, H, hc, hh⟩ := h
  obtain ⟨U, hg, ⟨S⟩⟩ := H (hc.symm ▸ hq)
  have he : (heavy G id r).card ≤ (heavy U id r).card :=
    heavy_card_of_subset fun i hi => (mem_heavy.mp hi).trans (k_mono hg id i)
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i⟩ := (inferInstance : Nonempty W)
  obtain ⟨j,hj⟩ := S.connected.exists_adj_of_nontrivial i
  let A : Tile U := ⟨S,i,j,hj⟩
  exact ⟨Option W, inferInstance, _, A.insertSphere.plane,
    Fintype.card_option.trans (congrArg (· + 1) hc), hh.trans (he.trans (heavy_fan U A.corners r))⟩

end SimpleGraph.Contacts
