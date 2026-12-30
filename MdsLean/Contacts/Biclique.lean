/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Plane

/-!
# Small complete bipartite subgraphs

Restrict the single embedding to the two shores and apply the triangular
face count. In particular three distinct vertices cannot have three
common neighbours.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {G : SimpleGraph V} {X Y : Finset V}

theorem Plane.full_shore (H : Plane G) (hx : X.card = 3)
    (h : ∀ i ∈ X, ∀ j ∉ X, G.Adj i j) : Fintype.card V ≤ 5 := by
  obtain ⟨T, ht, ⟨S⟩⟩ := H (hx ▸ card_le_univ X)
  have he : arcs G X Xᶜ = X.card * Xᶜ.card := by
    have hh (i : V) (hi : i ∈ X) : withinSet G Xᶜ i = Xᶜ := by
      exact filter_true_of_mem fun j hj => h i hi j (mem_compl.mp hj)
    rw [arcs, sum_congr rfl (g := fun _ => Xᶜ.card) (fun i hi => congrArg card (hh i hi)),
      sum_const, smul_eq_mul]
  have hl := arcs_mono ht X Xᶜ
  rw [he, hx] at hl
  have hc := S.cut_bound X
  have := card_add_card_compl X
  omega

theorem Plane.no_three_three (H : Plane G) (hx : X.card = 3)
    (h : ∀ i ∈ X, ∀ j ∈ Y, G.Adj i j) : Y.card ≤ 2 := by
  let R := X ∪ Y
  let A := univ.filter fun i : R => i.val ∈ X
  have ha : A.card = X.card := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro i hi
      exact ⟨⟨i, mem_union_left _ hi⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  have hn : Fintype.card ↥R ≤ 5 := by
    apply (H.induced R).full_shore (ha.trans hx)
    intro i hi j hj
    have hne : j.val ∉ X := fun hh => hj (mem_filter.mpr ⟨mem_univ _, hh⟩)
    exact h i.val (mem_filter.mp hi).2 j.val ((mem_union.mp j.property).resolve_left hne)
  have hd : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact G.irrefl (h i hi i hj)
  rw [Fintype.card_coe, show R = X ∪ Y from rfl, card_union_of_disjoint hd, hx] at hn
  omega

theorem Plane.common (H : Plane G) {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (h : ∀ i ∈ Y, G.Adj u i ∧ G.Adj v i ∧ G.Adj w i) :
    Y.card ≤ 2 := by
  apply H.no_three_three (X := {u, v, w})
  · simp [card_insert_of_notMem, huv, huw, hvw]
  · intro j hj i hi
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact (h i hi).1
    · exact (h i hi).2.1
    · exact (h i hi).2.2

end SimpleGraph.Contacts
