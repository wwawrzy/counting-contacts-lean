/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.MinorPlane

/-!
# Two explicit tests for excluded branch-set models
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*}
  {G H T : SimpleGraph V} {U : SimpleGraph W}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {A B C D E : Set V}

/-- Connected, nonempty branch set. -/
def Bag (G : SimpleGraph V) (A : Set V) := (G.induce A).Connected

/-- Two disjoint sets with an edge between them. -/
def Across (G : SimpleGraph V) (A B : Set V) :=
  Disjoint A B ∧ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

theorem Bag.inhabited (h : Bag G A) : A.Nonempty :=
  let v := Classical.choice (show (G.induce A).Connected from h).nonempty
  ⟨v.val,v.property⟩

theorem single (G : SimpleGraph V) (x : V) : Bag G {x} := by
  rw [Bag,connected_iff_exists_forall_reachable]
  exact ⟨⟨x,rfl⟩,fun ⟨y,h⟩ => (show y = x from h) ▸ Reachable.rfl⟩

theorem Across.swap (h : Across G A B) : Across G B A := by
  obtain ⟨hd,x,hx,y,hy,he⟩ := h
  exact ⟨hd.symm,y,hy,x,hx,he.symm⟩

theorem pair (h : G.Adj x y) : Across G {x} {y} :=
  ⟨by simpa using h.ne,x,rfl,y,rfl,h⟩

theorem into (hn : x ∉ A) (hy : y ∈ A) (he : G.Adj x y) : Across G {x} A :=
  ⟨Set.disjoint_singleton_left.mpr hn,x,rfl,y,hy,he⟩

/-- The order on the five indices lets us check each pair just once. -/
theorem no_five (H : G.IsPlanar) (ha : Bag G A) (hb : Bag G B) (hc : Bag G C)
    (hd : Bag G D) (he : Bag G E)
    (ab : Across G A B) (ac : Across G A C) (ad : Across G A D) (ae : Across G A E)
    (bc : Across G B C) (bd : Across G B D) (be : Across G B E)
    (cd : Across G C D) (ce : Across G C E) (de : Across G D E) : False := by
  let f : Fin 5 → Set V := ![A,B,C,D,E]
  have bag (i : Fin 5) : Bag G (f i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have asc (i j : Fin 5) (h : i < j) : Across G (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
    · exact ab
    · exact ac
    · exact ad
    · exact ae
    · exact bc
    · exact bd
    · exact be
    · exact cd
    · exact ce
    · exact de
  have all (i j : Fin 5) (h : i ≠ j) : Across G (f i) (f j) :=
    (lt_or_gt_of_ne h).elim (asc i j) (fun l => (asc j i l).swap)
  exact H.1 ⟨⟨f,fun i => (bag i).inhabited,fun i j h => (all i j h).1,bag,
    fun i j h => (all i j h.ne).2⟩⟩

theorem disjoint_three (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    Pairwise (fun i j : Fin 3 => Disjoint (![A,B,C] i) (![A,B,C] j)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  · exact ab
  · exact ac
  · exact ab.symm
  · exact bc
  · exact ac.symm
  · exact bc.symm

/-- Three disjoint sets on each shore, with all nine cross edges. -/
theorem no_bipartite {F : Set V} (H : G.IsPlanar)
    (ha : Bag G A) (hb : Bag G B) (hc : Bag G C) (hd : Bag G D) (he : Bag G E) (hf : Bag G F)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (de : Disjoint D E) (df : Disjoint D F) (ef : Disjoint E F)
    (ad : Across G A D) (ae : Across G A E) (af : Across G A F)
    (bd : Across G B D) (be : Across G B E) (bf : Across G B F)
    (cd : Across G C D) (ce : Across G C E) (cf : Across G C F) : False := by
  let f : Fin 3 ⊕ Fin 3 → Set V := Sum.elim ![A,B,C] ![D,E,F]
  have bag (i) : Bag G (f i) := by
    rcases i with i|i <;> fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
  have cross (i j) : Across G (f (.inl i)) (f (.inr j)) := by
    fin_cases i <;> fin_cases j
    · exact ad
    · exact ae
    · exact af
    · exact bd
    · exact be
    · exact bf
    · exact cd
    · exact ce
    · exact cf
  apply H.2
  refine ⟨⟨f,fun i => (bag i).inhabited,?_,bag,?_⟩⟩
  · rintro (i|i) (j|j) h
    · exact disjoint_three ab ac bc (fun e => h (congrArg Sum.inl e))
    · exact (cross i j).1
    · exact (cross j i).1.symm
    · exact disjoint_three de df ef (fun e => h (congrArg Sum.inr e))
  · rintro (i|i) (j|j) h
    · simp [completeBipartiteGraph] at h
    · exact (cross i j).2
    · exact (cross j i).swap.2
    · simp [completeBipartiteGraph] at h

end Wagner

end SimpleGraph.Contacts
