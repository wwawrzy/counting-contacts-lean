/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.LinkTour
import MdsLean.Contacts.StartArc
import Mathlib.Data.Finset.Sort

/-!
# Lemma 3.1. Choose the neighbors in cyclic order

A tour starts at the fixed neighbor u. Any representatives of the
different parts may be marked. We choose one such neighbor for each
contact and start at one of the chosen neighbors u. The other marks
delimit d − 2 gaps, where d is the number of contacts at the vertex.
A shorter prefix will suffice during the geometric construction of the
path. It starts at the same u and retains the same order.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] {T : SimpleGraph V} {S : Sphere T} {f : V → C}
  {v : V} {p : ℕ → V} {pos : ℕ → ℕ} {l : ℕ}

/-- An initial segment of the link of v with l + 1 marked positions.
If v already has a predecessor in its path then that predecessor comes
immediately before u in the link. -/
structure ChosenArc (S : Sphere T) (f : V → C) (v : V) (p : ℕ → V) (pos : ℕ → ℕ)
    (l : ℕ) : Prop where
  zero : pos 0 = 0
  mono : ∀ {i j}, i < j → j ≤ l → pos i < pos j
  fresh : ∀ {j i}, j ≤ l → i < j → f (p (pos i)) ≠ f (p (pos j))
  adj : ∀ i ≤ pos l, T.Adj v (p i)
  next : ∀ i < pos l, S.next v (p i) = p (i + 1)
  simple : ∀ {i j}, i ≤ pos l → j ≤ pos l → p i = p j → i = j
  other : ∀ i ≤ pos l, f (p i) ≠ f v
  prev : ∀ w, T.Adj v w → f w = f v → S.next v w = p 0

namespace ChosenArc

variable (A : ChosenArc S f v p pos l)
include A

theorem le {i j : ℕ} (h : i ≤ j) (hj : j ≤ l) : pos i ≤ pos j := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  exact (A.mono lt hj).le

theorem distinct {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l)
    (h : f (p (pos i)) = f (p (pos j))) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (A.fresh hj lt h).elim
  · exact eq
  exact (A.fresh hi gt h.symm).elim

theorem ready (hl : 1 ≤ l) :
    (Tile.mk S v (p 0) (A.adj 0 (Nat.zero_le _))).Ready f := by
  have one : 1 ≤ pos l := by
    have := A.mono (show 0 < l by omega) le_rfl
    rw [A.zero] at this
    exact this
  refine ⟨A.other 0 (Nat.zero_le _), ?_, A.prev⟩
  change f (S.next v (p 0)) ≠ f v
  rw [A.next 0 one]
  exact A.other 1 one

omit A in
/-- Choose one neighbor in each contacted part. Then fix one of these
neighbors as u and read the chosen vertices in cyclic order. -/
theorem choose (S : Sphere T) (single : ∀ w, f w = f v → w = v) (room : l + 1 ≤ k T f v) :
    ∃ p pos, ChosenArc S f v p pos l ∧ Wagner.Tour S v (nbr T v).card p ∧
      pos l < (nbr T v).card := by
  have contact (c : C) : ∃ z, c ∈ foreign T f v → T.Adj v z ∧ f z = c := by
    by_cases hc : c ∈ foreign T f v
    · obtain ⟨_, z, adj, label⟩ := mem_foreign.mp hc
      exact ⟨z, fun _ => ⟨adj, label⟩⟩
    exact ⟨v, fun h => (hc h).elim⟩
  choose pick chosen using contact
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (foreign T f v).card from
    lt_of_lt_of_le (Nat.zero_lt_succ _) room)
  obtain ⟨hu, eu⟩ := chosen c hc
  obtain ⟨p, R, start⟩ := Wagner.Tour.start S hu
  let d := (nbr T v).card
  let I := (range d).filter fun i => pick (f (p i)) = p i
  have covers : foreign T f v ⊆ I.image (fun i => f (p i)) := by
    intro b hb
    obtain ⟨adj, label⟩ := chosen b hb
    obtain ⟨i, hi, here⟩ := R.cover adj
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, by rw [here, label]⟩,
      (congrArg f here).trans label⟩
  have card : l + 1 ≤ I.card := room.trans ((card_le_card covers).trans card_image_le)
  let pos : ℕ → ℕ := fun i => if h : i < I.card then I.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have atPos (i) (hi : i ≤ l) : pos i ∈ I := by
    rw [show pos i = I.orderEmbOfFin rfl ⟨i, by omega⟩ from dif_pos (by omega)]
    exact orderEmbOfFin_mem _ _ _
  have last : pos l < (nbr T v).card := mem_range.mp (mem_filter.mp (atPos l le_rfl)).1
  have mono {i j : ℕ} (h : i < j) (hj : j ≤ l) : pos i < pos j := by
    have hi' : i < I.card := by omega
    have hj' : j < I.card := by omega
    unfold pos
    rw [dif_pos hi', dif_pos hj']
    exact (I.orderEmbOfFin rfl).strictMono (show (⟨i, hi'⟩ : Fin I.card) < ⟨j, hj'⟩ from h)
  refine ⟨p, pos, ⟨?_, mono, ?_, fun i _ => R.adj i, fun i _ => R.next i,
    fun {_ _} hi hj => R.inj (hi.trans_lt last) (hj.trans_lt last), ?_, ?_⟩, R, last⟩
  · have zero : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr R.pos, by rw [start, eu]⟩
    have h : 0 < I.card := by omega
    change (if h : 0 < I.card then I.orderEmbOfFin rfl ⟨0, h⟩ else 0) = 0
    rw [dif_pos h, orderEmbOfFin_zero rfl h]
    exact Nat.eq_zero_of_le_zero (min'_le _ _ zero)
  · intro j i hj hi eq
    have left := mem_filter.mp (atPos i (hi.le.trans hj))
    have right := mem_filter.mp (atPos j hj)
    have match' : p (pos i) = p (pos j) :=
      left.2.symm.trans ((congrArg pick eq).trans right.2)
    exact (mono hi hj).ne (R.inj (mem_range.mp left.1) (mem_range.mp right.1) match')
  · exact fun i _ e => (R.adj i).ne (single _ e).symm
  exact fun w h e => (h.ne (single w e).symm).elim

include A in
/-- Keep the same marked positions up to a specified cut. -/
theorem initial {m : ℕ} (hm : m ≤ l) : ChosenArc S f v p pos m where
  zero := A.zero
  mono h hj := A.mono h (hj.trans hm)
  fresh hj hi := A.fresh (hj.trans hm) hi
  adj _ hi := A.adj _ (hi.trans (A.le hm le_rfl))
  next _ hi := A.next _ (hi.trans_le (A.le hm le_rfl))
  simple hi hj := A.simple (hi.trans (A.le hm le_rfl)) (hj.trans (A.le hm le_rfl))
  other _ hi := A.other _ (hi.trans (A.le hm le_rfl))
  prev := A.prev

end ChosenArc

/-- After removing u from the cyclic list there are g + 1 marked positions.
The labels of all g + 2 marks, including u, give exactly the contacts. -/
structure MarkedLink (S : Sphere T) (f : V → C) (v : V) (p : ℕ → V) (pos : ℕ → ℕ)
    (g : ℕ) : Prop where
  arc : ChosenArc S f v p pos (g + 1)
  tour : Wagner.Tour S v (nbr T v).card p
  last : pos (g + 1) < (nbr T v).card
  labels : (range (g + 2)).image (fun i => f (p (pos i))) = foreign T f v

/-- Put one mark in each part met at v, starting with the fixed neighbor u. -/
theorem mark_all (S : Sphere T) (single : ∀ w, f w = f v → w = v)
    {g : ℕ} (size : g + 2 = k T f v) : ∃ p pos, MarkedLink S f v p pos g := by
  obtain ⟨p, pos, B, R, last⟩ := ChosenArc.choose S single
    (show g + 1 + 1 ≤ k T f v from size.le)
  refine ⟨p, pos, B, R, last, eq_of_subset_of_card_le ?_ ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    have le : i ≤ g + 1 := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_foreign.mpr ⟨B.other _ (B.le le le_rfl), _, R.adj _, rfl⟩
  rw [card_image_of_injOn, card_range, size]
  · exact le_rfl
  intro i hi j hj
  exact B.distinct (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))


end SimpleGraph.Contacts
