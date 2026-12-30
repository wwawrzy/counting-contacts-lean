/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Biclique
import MdsLean.Contacts.Embedding
import MdsLean.SimpleGraph.Planar.Basic

/-!
# From a spanning triangulation to the excluded minors

The union of the branch sets supports a connected partition. Its
quotient contains the proposed minor, so a single embedding of the
original graph suffices to exclude both obstructions.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] [Fintype C] {G : SimpleGraph V} {H : SimpleGraph C}

/-- Restrict to the branch vertices and recover the partition map. -/
theorem branch_partition (B : MinorModel H G) :
    ∃ (A : Finset V) (f : A → C), Parts (G.induce (A : Set V)) f ∧
      H ≤ shrink (G.induce (A : Set V)) f := by
  let A := univ.filter fun i => ∃ c, i ∈ B.branchSet c
  have hh (i : A) : ∃ c, i.val ∈ B.branchSet c := (mem_filter.mp i.property).2
  choose f hf using hh
  have eq (i : A) (c : C) (h : i.val ∈ B.branchSet c) : f i = c := by
    by_contra hn
    exact Set.disjoint_left.mp (B.disjoint _ _ hn) (hf i) h
  let lift (c : C) (i : B.branchSet c) : A :=
    ⟨i.val,mem_filter.mpr ⟨mem_univ _,c,i.property⟩⟩
  have he (c) (i : B.branchSet c) : f (lift c i) = c := eq _ _ i.property
  refine ⟨A,f,⟨?_,?_⟩,?_⟩
  · intro c
    obtain ⟨i,hi⟩ := B.nonempty c
    exact ⟨_,he c ⟨i,hi⟩⟩
  · intro c i j
    let x : B.branchSet c := ⟨i.val.val,by
      have hh := hf i.val
      rw [show f i.val = c from i.property] at hh
      exact hh⟩
    let y : B.branchSet c := ⟨j.val.val,by
      have hh := hf j.val
      rw [show f j.val = c from j.property] at hh
      exact hh⟩
    let a : G.induce (B.branchSet c) →g (G.induce (A : Set V)).induce {u | f u = c} :=
      ⟨fun u => ⟨lift c u,he c u⟩,fun {_ _} h => h⟩
    exact ((B.connected c).preconnected x y).map a
  · intro c d h
    obtain ⟨i,hi,j,hj,hij⟩ := B.adjacent c d h
    exact ⟨h.ne,_,_,he c ⟨i,hi⟩,he d ⟨j,hj⟩,hij⟩

theorem Plane.minor (h : Plane G) (hh : H.IsMinor G) : Plane H := by
  obtain ⟨B⟩ := hh
  obtain ⟨A,f,P,hf⟩ := branch_partition B
  exact ((h.induced A).quotient P).mono hf

omit [Fintype V] [Fintype C] in
theorem not_plane_five : ¬ Plane (completeGraph (Fin 5)) := by
  intro h
  obtain ⟨T,ht,⟨S⟩⟩ := h (by simp)
  have he : T = ⊤ := top_unique ht
  subst T
  have hd (i : Fin 5) : (nbr (⊤ : SimpleGraph (Fin 5)) i).card = 4 := by
    have hh := top_card i
    rw [Fintype.card_fin] at hh
    omega
  have hh := S.size
  simp [hd] at hh

omit [Fintype V] [Fintype C] in
theorem not_plane_three_three : ¬ Plane (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  intro h
  let X : Finset (Fin 3 ⊕ Fin 3) := univ.image Sum.inl
  have hx : X.card = 3 := by
    rw [show X = univ.image Sum.inl from rfl,card_image_of_injective _ Sum.inl_injective,
      card_univ,Fintype.card_fin]
  have hh := h.full_shore hx (by
    intro i hi j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    cases j with
    | inl b => exact (hj (mem_image_of_mem _ (mem_univ b))).elim
    | inr b => simp [completeBipartiteGraph])
  simp at hh

/-- Compatibility in the forward direction with the project predicate. -/
theorem Plane.isPlanar (h : Plane G) : G.IsPlanar :=
  ⟨fun he => not_plane_five (h.minor he),fun he => not_plane_three_three (h.minor he)⟩

end SimpleGraph.Contacts
