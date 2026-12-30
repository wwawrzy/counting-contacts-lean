/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Sewn

/-!
# Counting along the identified boundary

Add the contributions from the two disks, correcting only at common
vertices. For degrees this subtracts two per boundary vertex.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}
  {A : Disk T} {B : Disk U} {f : V → Z} {g : W → Z} {i j : V} {u v : W} {s t : Z} {G : SimpleGraph Z}

namespace Seam

variable (H : Seam A B f g)
include H

theorem on_sum (a : V → ℕ) (b : W → ℕ) (h : ∀ i u, f i = g u → a i = b u) :
    ∑ i ∈ A.rim, a i = ∑ u ∈ B.rim, b u := by
  haveI : Nonempty W := ⟨B.nonempty.choose⟩
  let k := fun z => b (Function.invFun g z)
  have hk (u) : k (g u) = b u := congrArg b (Function.leftInverse_invFun H.right u)
  have hs : ∑ i ∈ A.rim, a i = ∑ z ∈ A.rim.image f, k z := by
    rw [sum_image H.left.injOn]
    apply sum_congr rfl
    intro i hi
    obtain ⟨u,hu⟩ := (H.domain i).mp hi
    rw [hu,hk,h i u hu]
  rw [hs,H.rims,sum_image H.right.injOn]
  exact sum_congr rfl (fun u _ => hk u)

variable [Fintype Z]

theorem sum (k : Z → ℕ) :
    (∑ z, k z) + (∑ i ∈ A.rim, k (f i)) = (∑ i, k (f i)) + ∑ u, k (g u) := by
  have h := sum_union_inter (s₁ := univ.image f) (s₂ := univ.image g) (f := k)
  rw [H.union_all,H.shared,sum_image H.left.injOn,sum_image H.left.injOn,
    sum_image H.right.injOn] at h
  exact h

omit [Fintype W] H [Fintype Z] in
theorem off_sum (a : V → ℕ) (k : Z → ℕ) (h : ∀ i, i ∉ A.rim → k (f i) = a i) :
    (∑ i, k (f i)) + (∑ i ∈ A.rim, a i) = (∑ i, a i) + ∑ i ∈ A.rim, k (f i) := by
  have hs : ∑ i ∈ univ \ A.rim, k (f i) = ∑ i ∈ univ \ A.rim, a i :=
    sum_congr rfl (fun i hi => h i (mem_sdiff.mp hi).2)
  rw [← sum_sdiff (f := a) (subset_univ A.rim),
    ← sum_sdiff (f := fun i => k (f i)) (subset_univ A.rim),hs]
  ac_rfl

/-- At each shared vertex subtract a fixed correction c from the two totals. -/
theorem balance (a : V → ℕ) (b : W → ℕ) (k : Z → ℕ) (c : ℕ)
    (hl : ∀ i, i ∉ A.rim → k (f i) = a i) (hr : ∀ u, u ∉ B.rim → k (g u) = b u)
    (hc : ∀ i u, f i = g u → k (f i) + c = a i + b u) :
    (∑ z, k z) + A.rim.card * c = (∑ i, a i) + ∑ u, b u := by
  have hq : (∑ i ∈ A.rim, k (f i)) + A.rim.card * c =
      (∑ i ∈ A.rim, a i) + ∑ u ∈ B.rim, b u := by
    haveI : Nonempty W := ⟨B.nonempty.choose⟩
    let d := fun i => b (Function.invFun g (f i))
    have hd (i u) (hh : f i = g u) : d i = b u := by
      unfold d
      rw [hh,Function.leftInverse_invFun H.right u]
    have hn : ∑ i ∈ A.rim, (k (f i) + c) = ∑ i ∈ A.rim, (a i + d i) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨u,hu⟩ := (H.domain i).mp hi
      rw [hd i u hu,hc i u hu]
    rwa [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,H.on_sum d b hd] at hn
  have hm := H.on_sum (fun i => k (f i)) (fun u => k (g u)) (fun _ _ h => congrArg k h)
  have h1 := H.sum k
  have h2 := off_sum (A := A) (f := f) a k hl
  have h3 := off_sum (A := B) (f := g) b k hr
  dsimp only at hm
  omega

end Seam

theorem Sewn.size [Fintype Z] (H : Sewn A B f g G) :
    (∑ z, (nbr G z).card) + 12 = 6 * Fintype.card Z := by
  have hh := H.seam.balance (fun i => (nbr T i).card) (fun u => (nbr U u).card)
    (fun z => (nbr G z).card) 2 (fun _ h => H.off_degree h)
      (fun _ h => H.swap.off_degree h) (fun _ _ h => H.on_degree h)
  dsimp only at hh
  have h1 := A.size
  have h2 := B.size
  have h3 := H.seam.size
  have h4 := H.seam.length_eq
  omega

end SimpleGraph.Contacts
