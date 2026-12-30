/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Outside
import MdsLean.Contacts.JoinSides
import MdsLean.Contacts.ContractStep

/-!
# Completing a side across a pair of cut vertices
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

variable {A B : Finset V}

omit [Fintype V] [Fintype W] in
theorem quotient_minor {f : V → W} (h : Parts G f) : (shrink G f).IsMinor G := by
  refine ⟨⟨fun i => {x | f x = i},fun i => h.onto i,?_,?_,?_⟩⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun {x} hi hj =>
      hne ((show f x = i from hi).symm.trans hj)
  · intro i
    obtain ⟨x,hx⟩ := h.onto i
    exact { preconnected := h.conn i, nonempty := ⟨⟨x,hx⟩⟩ }
  · rintro i j ⟨_,u,v,hu,hv,he⟩
    exact ⟨u,hu,v,hv,he⟩

namespace Divide

variable (P : Divide G A B {x,y})

include P

/-- Collapse all vertices off A onto x. The resulting minor contains
both the induced side and the edge xy. -/
theorem side_minor (hg : Robust G 2) (hne : x ≠ y) :
    ∃ (H : SimpleGraph A) (a b : A), H.IsMinor G ∧ G.induce (A : Set V) ≤ H ∧
      a.val = x ∧ b.val = y ∧ H.Adj a b := by
  let a : A := ⟨x,P.first_in⟩
  let b : A := ⟨y,P.second_in⟩
  let f (i : V) : A := if hi : i ∈ A then ⟨i,hi⟩ else a
  have fix (i : A) : f i.val = i := dif_pos i.property
  have off (i) (hi : i ∉ A) : f i = a := dif_neg hi
  have pa : Parts G f := by
    refine ⟨fun i => ⟨i.val,fix i⟩,?_⟩
    intro i
    by_cases h : i = a
    · have eq : {j | f j = a} = {j | j ∉ A ∨ j = x} := by
        ext j
        by_cases hj : j ∈ A
        · change f j = a ↔ _
          rw [fix (⟨j,hj⟩ : A)]
          simp [hj,a,Subtype.ext_iff]
        · simp [off j hj,hj]
      rw [h,eq]; exact linked_iff.mp (P.outside hg hne)
    · have eq : {j | f j = i} = {i.val} := by
        ext j
        change f j = i ↔ j = i.val
        constructor
        · intro e
          by_cases hj : j ∈ A
          · rw [fix (⟨j,hj⟩ : A)] at e
            exact congrArg Subtype.val e
          exact (h (e.symm.trans (off j hj))).elim
        · rintro rfl; exact fix i
      rw [eq]
      exact (show (G.induce {i.val}).Connected from single G i.val).preconnected
  obtain ⟨u,hu,he⟩ := P.reaches_second hg hne
  refine ⟨_,a,b,quotient_minor pa,?_,rfl,rfl,?_,u,y,off u hu,fix b,he⟩
  · intro i j e
    exact ⟨e.ne,i.val,j.val,fix i,fix j,e⟩
  · exact fun h => hne (congrArg Subtype.val h)

theorem frame (hg : Robust G 2) (hne : x ≠ y) (hp : G.IsPlanar)
    (ih : Smaller.{l} (Fintype.card V)) : Framed G A x y := by
  obtain ⟨H,a,b,hm,hl,ha,hb,he⟩ := P.side_minor hg hne
  have hcard := P.larger
  rw [card_pair hne] at hcard
  have hn : 3 ≤ Fintype.card A := by rw [Fintype.card_coe]; omega
  obtain ⟨T,ht,⟨S⟩⟩ := ih _ _ P.smaller (planar_minor hp hm) hn
  exact ⟨T,S,a,b,hl.trans ht,ha,hb,ht he⟩

end Divide

end Wagner

end SimpleGraph.Contacts
