/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.FlipMap

/-!
# Projecting oriented faces along an edge contraction

Keep just old darts whose incident triangle has three distinct projected
corners. If each new dart has one such lift, its successor is the projection
of the third corner. This also covers a mere renaming of vertices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {p : V → C}

/-- Old darts which belong to a noncollapsed face. -/
def Sphere.survives (S : Sphere T) (p : V → C) (i j : V) : Prop :=
  T.Adj i j ∧ p i ≠ p j ∧ p j ≠ p (S.next i j) ∧ p (S.next i j) ≠ p i

/-- Conditions to splice links across a contracted edge. -/
structure Projection (T : SimpleGraph V) (p : V → C) where
  S : Sphere T
  together : ∀ {i j}, p i = p j → i ≠ j → T.Adj i j
  mate : ∀ {i j k}, T.Adj i j → T.Adj i k → p i = p j → p i = p k → j = k
  onto : ∀ {u v}, (shrink T p).Adj u v →
    ∃ i j, S.survives p i j ∧ p i = u ∧ p j = v
  unique : ∀ {i j k l}, S.survives p i j → S.survives p k l →
    p i = p k → p j = p l → i = k ∧ j = l

namespace Projection

variable (D : Projection T p) {i j k l : V} {u v : C}

include D in
theorem distinct (h : T.Adj i j) (h' : T.Adj i k) (e : p i = p j) (hne : j ≠ k) :
    p i ≠ p k := fun he => hne (D.mate h h' e he)

theorem rotated (h : D.S.survives p i j) : D.S.survives p j (D.S.next i j) := by
  refine ⟨D.S.second h.1, h.2.2.1, ?_, ?_⟩
  · rw [D.S.face h.1]; exact h.2.2.2
  · rw [D.S.face h.1]; exact h.2.1

def step (u v : C) : C :=
  if h : (shrink T p).Adj u v then
    p (D.S.next (D.onto h).choose (D.onto h).choose_spec.choose) else u

theorem at_step (h : D.S.survives p i j) :
    D.step (p i) (p j) = p (D.S.next i j) := by
  have he : (shrink T p).Adj (p i) (p j) := ⟨h.2.1, i, j, rfl, rfl, h.1⟩
  rw [step, dif_pos he]
  have hw := (D.onto he).choose_spec.choose_spec
  obtain ⟨hi, hj⟩ := D.unique hw.1 h hw.2.1 hw.2.2
  exact congrArg p (congrArg₂ D.S.next hi hj)

theorem face_rule (h : (shrink T p).Adj u v) :
    (shrink T p).Adj v (D.step u v) ∧ D.step v (D.step u v) = u := by
  obtain ⟨i, j, hu, rfl, rfl⟩ := D.onto h
  rw [D.at_step hu]
  exact ⟨⟨hu.2.2.1, j, _, rfl, rfl, D.S.second hu.1⟩, by
    rw [D.at_step (D.rotated hu), D.S.face hu.1]⟩

theorem first (h : (shrink T p).Adj u v) : (shrink T p).Adj u (D.step u v) := by
  obtain ⟨ha, he⟩ := D.face_rule h
  have hh := (D.face_rule ha).1
  rwa [he, adj_comm] at hh

/-- A noncollapsed pair of consecutive positions stays consecutive or
coincides with a single position after merging. -/
theorem move (P : C → Prop) (i : V)
    (hs : ∀ w, (shrink T p).Adj (p i) w → P w → P (D.step (p i) w))
    (h : T.Adj i j) (hne : p i ≠ p j) (hne' : p i ≠ p (D.S.next i j))
    (hp : P (p j)) : P (p (D.S.next i j)) := by
  by_cases e : p j = p (D.S.next i j)
  · exact e ▸ hp
  have hh := hs _ ⟨hne, i, j, rfl, rfl, h⟩ hp
  rwa [D.at_step ⟨h, hne, e, Ne.symm hne'⟩] at hh

/-- Traverse the arc at one endpoint from the first neighbour after the
contracted edge to the last neighbour before it. -/
theorem arc (P : C → Prop)
    (hs : ∀ w, (shrink T p).Adj (p i) w → P w → P (D.step (p i) w))
    (he : T.Adj i j) (eq : p i = p j)
    (hp : P (p (D.S.next i j))) : P (p (D.S.next j i)) := by
  let q := fun w => p i ≠ p w → P (p w)
  have last : p i ≠ p (D.S.next j i) :=
    D.distinct he (D.S.second he.symm) eq (D.S.first he.symm).ne
  suffices q (D.S.next j i) from this last
  refine D.S.around i q he (D.S.second he.symm) (fun h => (h eq).elim) ?_
  intro w hw hq hne
  by_cases e : p i = p w
  · have ew := D.mate he hw eq e
    exact ew ▸ hp
  · exact D.move P i hs hw e hne (hq e)

end Projection

namespace Projection

variable (D : Projection T p) {i j k l : V}

/-- One turn around an old link, splicing in the opposite arc when the
collapsed edge is encountered. -/
theorem one_link (P : C → Prop)
    (hs : ∀ w, (shrink T p).Adj (p i) w → P w → P (D.step (p i) w))
    (hj : T.Adj i j) (hk : T.Adj i k) (hij : p i ≠ p j) (hik : p i ≠ p k)
    (hp : P (p j)) : P (p k) := by
  let Q := fun w => if p i = p w then P (p (D.S.next i w)) else P (p w)
  have init : Q j := by simpa [Q, hij] using hp
  have moveQ (w : V) (hw : T.Adj i w) (hq : Q w) : Q (D.S.next i w) := by
    unfold Q at *
    by_cases h : p i = p w
    · have h' := D.distinct hw (D.S.first hw) h (D.S.second hw).ne
      rw [if_pos h] at hq
      rwa [if_neg h']
    · rw [if_neg h] at hq
      split
      · rename_i e
        have hstep : ∀ v, (shrink T p).Adj (p (D.S.next i w)) v →
            P v → P (D.step (p (D.S.next i w)) v) := by rw [← e]; exact hs
        have hin : P (p (D.S.next (D.S.next i w) i)) := by rw [D.S.back hw]; exact hq
        exact D.arc P hstep (D.S.first hw).symm e.symm hin
      · rename_i ne
        exact D.move P i hs hw h ne hq
  simpa only [Q, if_neg hik] using D.S.around i Q hj hk init moveQ

/-- After contraction, all the new neighbours lie on a single link. -/
theorem around (u : C) (P : C → Prop) {v w : C} (hv : (shrink T p).Adj u v)
    (hw : (shrink T p).Adj u w) (hp : P v)
    (hs : ∀ z, (shrink T p).Adj u z → P z → P (D.step u z)) : P w := by
  obtain ⟨i, j, h1, rfl, rfl⟩ := D.onto hv
  obtain ⟨k, l, h2, he, rfl⟩ := D.onto hw
  by_cases e : k = i
  · subst k
    exact D.one_link P hs h1.1 h2.1 h1.2.1 h2.2.1 hp
  have ha := D.together he e
  have hn := D.distinct ha (D.S.first ha) he (D.S.second ha).ne
  have hn' : p i ≠ p (D.S.next k i) := he ▸ hn
  have hmid := D.one_link P hs h1.1 (D.S.second ha) h1.2.1 hn' hp
  rw [← he] at hs
  exact D.one_link P hs (D.S.first ha) h2.1 hn h2.2.1 hmid

end Projection

omit [Fintype V] in
/-- A quotient of a preconnected graph is preconnected. -/
theorem shrink_connected (h : T.Preconnected) (hp : Function.Surjective p) :
    (shrink T p).Preconnected := by
  intro u v
  obtain ⟨i, rfl⟩ := hp u
  obtain ⟨j, rfl⟩ := hp v
  have hh := (reachable_iff_reflTransGen i j).mp (h i j)
  induction hh with
  | refl => exact Reachable.rfl
  | @tail a b _ he ih =>
    by_cases eq : p a = p b
    · exact eq ▸ ih
    · exact ih.trans (Adj.reachable (G := shrink T p) ⟨eq, a, b, rfl, rfl, he⟩)

namespace Projection

variable [Fintype C] (D : Projection T p)

/-- Counting the lifted darts determines the size after contraction. -/
theorem count :
    ((rows (nbr T)).filter fun e => D.S.survives p e.1 e.2).card =
      (rows (nbr (shrink T p))).card := by
  refine card_bij (fun e _ => (p e.1, p e.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have hh := (mem_filter.mp h).2
    exact mem_rows.mpr (mem_nbr.mpr ⟨hh.2.1, i, j, rfl, rfl, hh.1⟩)
  · rintro ⟨i, j⟩ h ⟨k, l⟩ h' e
    have hh := D.unique (mem_filter.mp h).2 (mem_filter.mp h').2
      (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact Prod.ext hh.1 hh.2
  · rintro ⟨u, v⟩ h
    obtain ⟨i, j, hh, rfl, rfl⟩ := D.onto (mem_nbr.mp (mem_rows.mp h))
    exact ⟨(i,j), mem_filter.mpr ⟨mem_rows.mpr (mem_nbr.mpr hh.1), hh⟩, rfl⟩

def sphere (hp : Function.Surjective p)
    (hc : ((rows (nbr T)).filter fun e => D.S.survives p e.1 e.2).card + 12 =
      6 * Fintype.card C) : Sphere (shrink T p) where
  next := D.step
  first := D.first
  second h := (D.face_rule h).1
  face h := (D.face_rule h).2
  around := D.around
  connected := shrink_connected D.S.connected hp
  size := by rwa [D.count, card_rows] at hc

end Projection

end SimpleGraph.Contacts
