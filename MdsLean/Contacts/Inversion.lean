/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Plane

/-!
# Counting orbits of inversion

For the existence direction of the (3,6) triangulation theorem, quotient
a triangular lattice on a torus by v ↦ −v. This file counts singleton
and two-element fibres independently of the graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {A : Type*} [AddCommGroup A]

/-- A concrete labelling of the orbits of v ↦ −v. -/
structure Fold (A V : Type*) [AddCommGroup A] where
  p : A → V
  onto : Function.Surjective p
  same : ∀ i j, p i = p j ↔ i = j ∨ i = -j

namespace Fold

variable (F : Fold A V) {i j : A}

theorem neg (i : A) : F.p (-i) = F.p i := (F.same _ _).mpr (.inr rfl)

/-- Two possible representatives, chosen by taking the ordinary quotient. -/
theorem exists_fold (A : Type) [AddCommGroup A] [Fintype A] :
    ∃ (W : Type) (_ : Fintype W), Nonempty (Fold A W) := by
  let R : Setoid A := ⟨fun i j => i = j ∨ i = -j, by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro a b (rfl | rfl)
      · exact .inl rfl
      · exact .inr (neg_neg b).symm
    · rintro a b c (rfl | h) (e | e)
      · exact .inl e
      · exact .inr e
      · exact .inr (h.trans (congrArg Neg.neg e))
      · exact .inl (h.trans ((congrArg Neg.neg e).trans (neg_neg _)))⟩
  refine ⟨Quotient R, Fintype.ofFinite _, ⟨⟨Quotient.mk R, Quotient.mk_surjective, ?_⟩⟩⟩
  exact fun i j => ⟨Quotient.exact, @Quotient.sound _ R i j⟩

variable [Fintype A]

def fixed (A : Type*) [AddCommGroup A] [Fintype A] : Finset A :=
  univ.filter fun i => i = -i

@[simp] theorem mem_fixed : i ∈ fixed A ↔ i = -i := by simp [fixed]

/-- Images of the fixed points are the degree-three vertices. -/
def tips := (fixed A).image F.p

theorem mem_tips (i : A) : F.p i ∈ F.tips ↔ i = -i := by
  rw [tips, mem_image]
  constructor
  · rintro ⟨j, hj, he⟩
    have hh := mem_fixed.mp hj
    rcases (F.same _ _).mp he with rfl | e
    · exact hh
    · rw [e, neg_neg] at hh
      exact hh.symm
  · exact fun h => ⟨i, mem_fixed.mpr h, rfl⟩

theorem tips_card : F.tips.card = (fixed A).card := by
  apply card_image_iff.mpr
  intro i _ j hj he
  exact ((F.same _ _).mp he).elim id (fun e => e.trans (mem_fixed.mp hj).symm)

theorem fibre (i : A) : (univ.filter fun j => F.p j = F.p i) = {i, -i} := by
  ext j
  simp [F.same]

theorem fibre_size (v : V) :
    (univ.filter fun j => F.p j = v).card = if v ∈ F.tips then 1 else 2 := by
  obtain ⟨i, rfl⟩ := F.onto v
  rw [F.fibre]
  simp only [F.mem_tips]
  split
  · rename_i h
    rw [← h, insert_eq_of_mem (mem_singleton_self _), card_singleton]
  · rename_i h
    exact card_pair h

variable [Fintype V]

theorem card : Fintype.card A = 2 * F.tipsᶜ.card + F.tips.card := by
  have count := card_eq_sum_card_fiberwise (s := (univ : Finset A))
    (t := (univ : Finset V)) (f := F.p) (fun _ _ => mem_univ _)
  rw [card_univ] at count
  simp_rw [F.fibre_size] at count
  rw [← sum_add_sum_compl F.tips] at count
  have low : (∑ v ∈ F.tips, if v ∈ F.tips then 1 else 2) = F.tips.card := by
    rw [sum_congr rfl (g := fun _ => 1) (fun v hv => if_pos hv)]
    simp
  have hi : (∑ v ∈ F.tipsᶜ, if v ∈ F.tips then 1 else 2) = F.tipsᶜ.card * 2 := by
    rw [sum_congr rfl (g := fun _ => 2) (fun v hv => if_neg (mem_compl.mp hv))]
    simp
  rw [low, hi] at count
  omega

end Fold

end SimpleGraph.Contacts
