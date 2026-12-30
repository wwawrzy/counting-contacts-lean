/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.StarPath
import MdsLean.Contacts.SideMinor

/-!
# Lemma 4.3. Moving vertices to other parts

We fix a part p of a connected partition and let I be a set of other parts.
Some vertices of p move to a part with which they have a contact, until the
contacts of every other vertex of p form a clique. Each move creates a new
edge between two parts in I. So only few vertices move.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- A class of finite graphs that is closed under taking minors. -/
def MinorClosed (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    F V G → H.IsMinor G → F W H

/-- The degrees in a graph of the class add up to at most D times the number
of its vertices. -/
def DegreeBound (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (D : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), F V G →
    (∑ x, (nbr G x).card) ≤ D * Fintype.card V

section Arcs

variable {C : Type*} {H H' : SimpleGraph C} {I : Finset C} {c d : C}

theorem arcs_pairs (H : SimpleGraph C) (A B : Finset C) :
    arcs H A B = ((A ×ˢ B).filter fun e => H.Adj e.1 e.2).card := by
  unfold arcs withinSet
  simp_rw [card_filter]
  rw [sum_product]

/-- One new edge between two vertices of I gives two new arcs. -/
theorem arcs_add_two (h : ∀ a ∈ I, ∀ b ∈ I, H.Adj a b → H'.Adj a b) (hc : c ∈ I) (hd : d ∈ I)
    (hn : ¬ H.Adj c d) (ha : H'.Adj c d) : arcs H I I + 2 ≤ arcs H' I I := by
  rw [arcs_pairs, arcs_pairs]
  set E := (I ×ˢ I).filter fun e => H.Adj e.1 e.2 with hE
  have h1 : (d, c) ∉ E := fun h => hn (mem_filter.mp h).2.symm
  have h2 : (c, d) ∉ insert (d, c) E := by
    rw [mem_insert, not_or]
    exact ⟨fun e => ha.ne (congrArg Prod.fst e), fun h => hn (mem_filter.mp h).2⟩
  rw [show E.card + 2 = (insert (c, d) (insert (d, c) E)).card by
    rw [card_insert_of_notMem h2, card_insert_of_notMem h1]]
  refine card_le_card ?_
  intro e he
  rcases mem_insert.mp he with rfl | he
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hc, hd⟩, ha⟩
  rcases mem_insert.mp he with rfl | he
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, hc⟩, ha.symm⟩
  · obtain ⟨h3, h4⟩ := mem_filter.mp he
    obtain ⟨h5, h6⟩ := mem_product.mp h3
    exact mem_filter.mpr ⟨h3, h _ h5 _ h6 h4⟩

/-- A vertex whose degree is at most the average. -/
theorem small_vertex {D : ℕ} (hI : I.Nonempty) (h : arcs H I I ≤ D * I.card) :
    ∃ v ∈ I, (withinSet H I v).card ≤ D := by
  refine exists_le_of_sum_le hI (h.trans ?_)
  rw [sum_const, smul_eq_mul, mul_comm]

end Arcs

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {D s n : ℕ}
  {V C : Type} [Fintype V] {G : SimpleGraph V} {f g : V → C} {p : C} {I : Finset C}

/-- Some vertices of the part p move to a part with which they have a contact. -/
def Moved (G : SimpleGraph V) (f : V → C) (p : C) (g : V → C) : Prop :=
  ∀ u, g u ≠ f u → f u = p ∧ g u ∈ foreign G f u

theorem Moved.fix (h : Moved G f p g) {y : V} (hy : f y ≠ p) : g y = f y :=
  by_contra fun e => hy (h y e).1

/-- The graph on the other parts after the move is a minor. -/
theorem Moved.minor (h : Moved G f p g) (P : Parts G f) (hI : p ∉ I) :
    ((shrink G g).induce (I : Set C)).IsMinor G := by
  refine ⟨⟨fun c => {u | g u = c.val}, ?_, ?_, ?_, ?_⟩⟩
  · intro c
    have hc : c.val ≠ p := fun e => hI (e ▸ c.property)
    obtain ⟨u, hu⟩ := P.onto c.val
    exact ⟨u, (h.fix (by rwa [hu])).trans hu⟩
  · intro a b hne
    exact Set.disjoint_left.mpr fun u ha hb =>
      hne (Subtype.ext ((show g u = a.val from ha).symm.trans hb))
  · intro c
    have hc : c.val ≠ p := fun e => hI (e ▸ c.property)
    obtain ⟨o, ho⟩ := P.onto c.val
    have go : g o = c.val := (h.fix (by rwa [ho])).trans ho
    have inside (u : V) (hu : f u = c.val) : ∃ hv : g u = c.val,
        (G.induce {u | g u = c.val}).Reachable ⟨o, go⟩ ⟨u, hv⟩ := by
      have key : ∃ (_ : f u = c.val) (hv : g u = c.val),
          (G.induce {u | g u = c.val}).Reachable ⟨o, go⟩ ⟨u, hv⟩ := by
        refine P.propagate (p := fun v => ∃ (_ : f v = c.val) (hv : g v = c.val),
          (G.induce {u | g u = c.val}).Reachable ⟨o, go⟩ ⟨v, hv⟩) (ho.trans hu.symm)
          ⟨ho, go, Reachable.rfl⟩ ?_
        rintro a b hab he ⟨h1, h2, h3⟩
        have h4 : f b = c.val := hab.symm.trans h1
        have h5 : g b = c.val := (h.fix (by rwa [h4])).trans h4
        exact ⟨h4, h5, h3.trans
          (show (G.induce {u | g u = c.val}).Adj ⟨a, h2⟩ ⟨b, h5⟩ from he).reachable⟩
      exact key.2
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨o, go⟩, ?_⟩
    rintro ⟨u, hu⟩
    by_cases e : g u = f u
    · exact (inside u (e.symm.trans hu)).choose_spec
    · obtain ⟨_, hm⟩ := h u e
      obtain ⟨_, y, he, hy⟩ := mem_foreign.mp hm
      obtain ⟨h1, h2⟩ := inside y (hy.trans hu)
      exact h2.trans (show (G.induce {u | g u = c.val}).Adj ⟨y, h1⟩ ⟨u, hu⟩ from he.symm).reachable
  · rintro a b ⟨_, u, v, hu, hv, he⟩
    exact ⟨u, hu, v, hv, he⟩

/-- The bound on the degrees holds for the parts in I after the move. -/
theorem Moved.arcs_le (h : Moved G f p g) (hF : MinorClosed F) (hD : DegreeBound F D)
    (hG : F V G) (P : Parts G f) (hI : p ∉ I) : arcs (shrink G g) I I ≤ D * I.card := by
  have h1 := hD _ _ (hF _ _ _ _ hG (h.minor P hI))
  rw [arcs_induce] at h1
  simpa using h1

/-- Contractions. We consider the vertices of S one after another. If two
contacts of x are not adjacent yet, x moves to one of them. -/
theorem move_to_cliques (hI : p ∉ I) (S : Finset V)
    (hS : ∀ x ∈ S, f x = p ∧ foreign G f x ⊆ I) :
    ∃ g : V → C, Moved G f p g ∧ (∀ u, g u ≠ f u → u ∈ S) ∧
      2 * (univ.filter fun u => g u ≠ f u).card ≤ arcs (shrink G g) I I ∧
      ∀ x ∈ S, g x = f x → ∀ c ∈ foreign G f x, ∀ d ∈ foreign G f x, c ≠ d →
        (shrink G g).Adj c d := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨f, fun u h => (h rfl).elim, fun u h => (h rfl).elim, by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨g, hg, hs, hc, hq⟩ := ih fun y hy => hS y (mem_insert_of_mem hy)
    obtain ⟨hxp, hxI⟩ := hS x (mem_insert_self _ _)
    have gx : g x = f x := by_contra fun e => hx (hs x e)
    by_cases hh : ∀ c ∈ foreign G f x, ∀ d ∈ foreign G f x, c ≠ d → (shrink G g).Adj c d
    · refine ⟨g, hg, fun u hu => mem_insert_of_mem (hs u hu), hc, ?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact fun _ => hh
      · exact hq y hy
    push Not at hh
    obtain ⟨c, hcx, d, hdx, hne, hadj⟩ := hh
    have gx' : Function.update g x c x = c := Function.update_self ..
    have go {u : V} (hu : u ≠ x) : Function.update g x c u = g u := Function.update_of_ne hu ..
    set g' := Function.update g x c with hg'
    have up {a b : C} (ha : a ∈ I) (hb : b ∈ I) (he : (shrink G g).Adj a b) :
        (shrink G g').Adj a b := by
      obtain ⟨hab, u, v, hu, hv, he⟩ := he
      have h1 : u ≠ x := by
        rintro rfl
        exact hI (hxp ▸ gx ▸ hu ▸ ha)
      have h2 : v ≠ x := by
        rintro rfl
        exact hI (hxp ▸ gx ▸ hv ▸ hb)
      exact ⟨hab, u, v, (go h1).trans hu, (go h2).trans hv, he⟩
    have new : (shrink G g').Adj c d := by
      obtain ⟨hd, y, he, hy⟩ := mem_foreign.mp hdx
      have hyp : f y ≠ p := by rw [hy, ← hxp]; exact hd
      have hyx : y ≠ x := fun e => hyp (e ▸ hxp)
      exact ⟨hne, x, y, gx', (go hyx).trans ((hg.fix hyp).trans hy), he⟩
    refine ⟨g', ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases e : u = x
      · subst e
        rw [gx']
        exact ⟨hxp, hcx⟩
      · rw [go e] at hu ⊢
        exact hg u hu
    · intro u hu
      by_cases e : u = x
      · exact e ▸ mem_insert_self _ _
      · rw [go e] at hu
        exact mem_insert_of_mem (hs u hu)
    · have h1 : (univ.filter fun u => g' u ≠ f u) ⊆
          insert x (univ.filter fun u => g u ≠ f u) := by
        intro u hu
        have hu := (mem_filter.mp hu).2
        by_cases e : u = x
        · exact mem_insert.mpr (.inl e)
        · rw [go e] at hu
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hu⟩)
      have h2 := arcs_add_two (fun a ha b hb he => up ha hb he) (hxI hcx) (hxI hdx) hadj new
      have h3 := (card_le_card h1).trans (card_insert_le _ _)
      omega
    · intro y hy hyf a ha b hb hab
      rcases mem_insert.mp hy with rfl | hy'
      · exact ((mem_foreign.mp hcx).1 (gx'.symm.trans hyf)).elim
      · have hyx : y ≠ x := fun e => hx (e ▸ hy')
        rw [go hyx] at hyf
        have h1 := (hS y hy).2
        exact up (h1 ha) (h1 hb) (hq y hy' hyf a ha b hb hab)

end SimpleGraph.Contacts
