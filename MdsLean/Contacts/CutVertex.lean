/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SideMinor

/-!
# Joining the sides at one vertex or across a disconnected graph
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

universe l

variable {V W : Type l} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {A B D : Finset V}

namespace Divide

variable (P : Divide G A B {x})
include P

/-- Extend the right side by one vertex y from the left. Within this
side its only possible neighbour is x, so we add it as a leaf at x. -/
theorem leaf_frame (h : Plane (G.induce (B : Set V))) (hy : y ∈ A) (hn : y ≠ x) :
    Framed G (insert y B) y x := by
  have hb : y ∉ B := fun he => hn (mem_singleton.mp ((P.both y).mp ⟨hy,he⟩))
  let b : B := ⟨x,((P.both x).mpr (by simp)).2⟩
  let C := insert y B
  let f : Option B → C
    | none => ⟨y,mem_insert_self _ _⟩
    | some i => ⟨i.val,mem_insert_of_mem i.property⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_,?_⟩
    · rintro ⟨i,hi⟩
      rcases mem_insert.mp hi with rfl|hin
      · exact ⟨none,rfl⟩
      · exact ⟨some ⟨i,hin⟩,rfl⟩
    · rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe,card_insert_of_notMem hb]
  have hcard := P.swap.larger
  rw [card_singleton] at hcard
  have hn3 : 3 ≤ Fintype.card (Option B) := by
    rw [Fintype.card_option,Fintype.card_coe]; omega
  obtain ⟨T,ht,⟨S⟩⟩ := h.leaf b hn3
  have single (i : B) (he : G.Adj y i.val) : i ∈ ({b} : Finset B) := by
    have ha := ((P.edges _ _ he).resolve_right (fun g => hb g.1)).2
    exact mem_singleton.mpr (Subtype.ext (mem_singleton.mp ((P.both _).mp ⟨ha,i.property⟩)))
  refine ⟨_,S.rename hf,f none,f (some b),?_,rfl,rfl,hf.1.ne (show (none : Option B) ≠ some b by simp),none,some b,
    rfl,rfl,ht (fan_left.mpr (mem_singleton_self _))⟩
  intro i j he
  obtain ⟨i,rfl⟩ := hf.2 i
  obtain ⟨j,rfl⟩ := hf.2 j
  refine ⟨he.ne,i,j,rfl,rfl,ht ?_⟩
  change G.Adj (f i).val (f j).val at he
  rcases i with _|i <;> rcases j with _|j
  · exact (G.irrefl he).elim
  · exact single j he
  · exact single i he.symm
  · exact he

theorem at_one (hn : 3 ≤ A.card) (hp : G.IsPlanar)
    (ih : Smaller.{l} (Fintype.card V)) : Plane G := by
  have hc : 3 ≤ Fintype.card A := by rwa [Fintype.card_coe]
  obtain ⟨T,ht,⟨S⟩⟩ := ih _ _ P.smaller (hp.induce A) hc
  let a : A := ⟨x,((P.both x).mpr (by simp)).1⟩
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,he⟩ := S.connected.exists_adj_of_nontrivial a
  have hj : b.val ≠ x := fun h => he.ne (Subtype.ext h.symm)
  have hl : Framed G A b.val x := ⟨T,S,b,a,ht,rfl,rfl,he.symm⟩
  have hr := P.leaf_frame (ih _ _ P.swap.smaller (hp.induce B)) b.property hj
  exact (P.enlarge b.property (by rw [card_singleton]; omega)).join hl hr

omit P in
theorem at_most_one (Q : Divide G A B D) (hd : D.card ≤ 1) (hn : 3 ≤ A.card)
    (hp : G.IsPlanar) (ih : Smaller.{l} (Fintype.card V)) : Plane G := by
  by_cases h : D.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact Q.at_one hn hp ih
  have he : D = ∅ := card_eq_zero.mp (by omega)
  subst D
  obtain ⟨i,hi,_⟩ := Q.left
  exact (Q.enlarge hi (by simp; omega)).at_one hn hp ih

end Divide

end Wagner

end SimpleGraph.Contacts
