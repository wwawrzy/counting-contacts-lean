/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.OpenAt
import MdsLean.Contacts.Examples

/-!
# Doubling all original degrees by filling every face

The embedding of the original graph is kept explicitly so that later
insertions can still be made along the edges of that graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W : Type} [Fintype W] {G : SimpleGraph W} {m n q r : ℕ} {d : W → ℕ}

/-- A larger triangulation retaining G and meeting prescribed lower
bounds d at its old vertices. The order of the new graph is q. -/
def Expanded (G : SimpleGraph W) (q : ℕ) (d : W → ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (U : SimpleGraph Z) (_ : Sphere U) (f : W → Z),
    Function.Injective f ∧ (∀ i j, G.Adj i j → U.Adj (f i) (f j)) ∧
    Fintype.card Z = q ∧ ∀ i, d i ≤ (nbr U (f i)).card

omit [Fintype W] in
theorem Expanded.weaken {e : W → ℕ} (H : Expanded G q d) (he : ∀ i, e i ≤ d i) :
    Expanded G q e := by
  obtain ⟨Z, _, U, S, f, hf, hg, hc, h⟩ := H
  exact ⟨Z,inferInstance,U,S,f,hf,hg,hc,fun i => (he i).trans (h i)⟩

theorem Expanded.single (H : Expanded G q d) (hd : ∀ i, r ≤ d i) :
    SingleHigh r q (Fintype.card W) := by
  obtain ⟨Z, _, U, S, f, hf, _, hc, h⟩ := H
  refine ⟨Z,inferInstance,U,S.plane,hc,?_⟩
  have hh := card_image_of_injective (univ : Finset W) hf
  rw [card_univ] at hh
  refine hh.ge.trans (heavy_card_of_subset ?_)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  rw [k_id]
  exact (hd i).trans (h i)

/-- Fill all triangles with corners in X. -/
theorem fill_faces {W : Type} [Fintype W] {G : SimpleGraph W} (S : Sphere G)
    (X : Finset W) {n : ℕ} (hn : (S.inside X).card = 3 * n) :
    Expanded G (Fintype.card W + n)
      (fun i => (nbr G i).card + (S.openAt X i).card) := by
  cases n with
  | zero =>
    have he : S.inside X = ∅ := card_eq_zero.mp hn
    refine ⟨W,inferInstance,G,S,id,Function.injective_id,fun _ _ h => h,rfl,?_⟩
    intro i
    simp [Sphere.openAt,he]
  | succ n =>
    obtain ⟨A,rfl,hA⟩ := S.available (X := X) (by omega)
    have h := A.open_total hA
    obtain ⟨Z, _, U, P, f, hf, hg, hc, hd⟩ :=
      fill_faces A.insertSphere (X.image some) (n := n) (by omega)
    refine ⟨Z,inferInstance,U,P,fun i => f (some i),hf.comp (Option.some_injective W),
      fun i j he => hg _ _ (fan_some.mpr he),?_,?_⟩
    · rw [Fintype.card_option] at hc
      omega
    · intro i
      dsimp only
      rw [← A.credit hA i]
      exact hd (some i)
termination_by n

theorem Sphere.double_degrees (S : Sphere G) :
    Expanded G (3 * Fintype.card W - 4) (fun i => 2 * (nbr G i).card) := by
  have hn := S.initial
  have hh := fill_faces S univ (n := 2 * Fintype.card W - 4) (by omega)
  rw [show Fintype.card W + (2 * Fintype.card W - 4) = 3 * Fintype.card W - 4 by omega] at hh
  exact hh.weaken fun i => by rw [S.all_open]; omega

/-- Pad an example by arbitrary face insertions. -/
theorem SingleHigh.pad {r a : ℕ} (H : SingleHigh r m a) (hm : 3 ≤ m) (hq : m ≤ q) :
    SingleHigh r q a := by
  induction q, hq using Nat.le_induction with
  | base => exact H
  | succ n _ ih => exact ih.next (by omega)

end SimpleGraph.Contacts
