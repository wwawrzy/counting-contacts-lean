/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.LinkTour

/-!
# Separating two sets of marked vertices on a link

Three common marks or four alternating marks are the only obstacles.
Choose a point marked only by Y if possible. Between the first and last
X in that linear order there can be no Y. Otherwise exactly two Y marks
remain and one of the intervening arcs is free of X marks.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {p : ℕ → V} {X Y : V → Prop}

/-- At least two different marked points. -/
def Two (X : V → Prop) : Prop := ∃ i j, X i ∧ X j ∧ i ≠ j

/-- Two closed arcs meeting at positions 0 and k. -/
structure Gap (p : ℕ → V) (n k : ℕ) (X Y : V → Prop) : Prop where
  pos : 1 ≤ k
  short : k < n
  first : ∀ i < n, Y (p i) → i ≤ k
  rest : ∀ i < n, X (p i) → i = 0 ∨ k ≤ i

/-- Forbidden patterns, read starting at a Y mark. -/
structure Clear (p : ℕ → V) (n : ℕ) (X Y : V → Prop) : Prop where
  alternating : ∀ i j k, 0 < i → i < j → j < k → k < n →
    X (p i) → Y (p j) → X (p k) → False
  triple : ∀ i j, 0 < i → i < j → j < n →
    X (p 0) → X (p i) → Y (p i) → X (p j) → Y (p j) → False

namespace Tour

variable (R : Tour S o n p)
include R

/-- A gap through the end of the current enumeration. -/
theorem wrap_gap (hab : a < b) (hb : b < n)
    (hx : ∀ i < n, X (p i) → a ≤ i ∧ i ≤ b)
    (hy : ∀ i, a < i → i < b → ¬ Y (p i)) :
    Gap (fun i => p (b+i)) n (n+a-b) X Y := by
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i hi h
    change Y (p (b+i)) at h
    by_contra hn
    rw [show b+i = n+(b+i-n) by omega,R.wrap] at h
    exact hy _ (by omega) (by omega) h
  · intro i hi h
    change X (p (b+i)) at h
    by_cases hn : b+i < n
    · have := hx _ hn h
      omega
    · rw [show b+i = n+(b+i-n) by omega,R.wrap] at h
      have := hx _ (by omega) h
      omega

theorem extremes (hX : Two X) (hx : ∀ x, X x → T.Adj o x) :
    ∃ a b, a < b ∧ b < n ∧ X (p a) ∧ X (p b) ∧
      ∀ i < n, X (p i) → a ≤ i ∧ i ≤ b := by
  obtain ⟨x,y,h1,h2,hne⟩ := hX
  obtain ⟨i,hi,rfl⟩ := R.cover (hx _ h1)
  obtain ⟨j,hj,rfl⟩ := R.cover (hx _ h2)
  let A := (range n).filter (fun k => X (p k))
  have hi' : i ∈ A := mem_filter.mpr ⟨mem_range.mpr hi,h1⟩
  have hj' : j ∈ A := mem_filter.mpr ⟨mem_range.mpr hj,h2⟩
  have ha : A.Nonempty := ⟨i,hi'⟩
  have h (u) (hu : u ∈ A) := And.intro (min'_le A u hu) (le_max' A u hu)
  have hl := mem_filter.mp (min'_mem A ha)
  have hr := mem_filter.mp (max'_mem A ha)
  refine ⟨A.min' ha,A.max' ha,?_,mem_range.mp hr.1,hl.2,hr.2,
    fun k hk e => h _ (mem_filter.mpr ⟨mem_range.mpr hk,e⟩)⟩
  have := h i hi'
  have := h j hj'
  have : i ≠ j := fun he => hne (congrArg p he)
  omega

theorem separate (hX : Two X) (hx : ∀ i, X i → T.Adj o i) (h0 : ¬ X (p 0))
    (L : Clear p n X Y) : ∃ q k, Tour S o n q ∧ Gap q n k X Y := by
  obtain ⟨a,b,ha,hb,h1,h2,e⟩ := R.extremes hX hx
  have hp : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ h1)
  exact ⟨_,_,R.rotate b,R.wrap_gap ha hb e
    (fun i hi hj h => L.alternating a i b hp hi hj hb h1 h h2)⟩

theorem two_common (hY : Two Y) (hy : ∀ i, Y i → T.Adj o i)
    (hs : ∀ i, Y i → X i) (h0 : Y (p 0)) (L : Clear p n X Y) :
    ∃ q k, Tour S o n q ∧ Gap q n k X Y := by
  obtain ⟨a,b,ha,hb,_,h2,_⟩ := R.extremes hY hy
  have hp : 0 < b := by omega
  have h (i) (hi : i < n) (he : Y (p i)) : i = 0 ∨ i = b := by
    by_contra! h
    rcases lt_or_gt_of_ne h.2 with ht|ht
    · exact L.triple i b (by omega) ht hb (hs _ h0) (hs _ he) he (hs _ h2) h2
    · exact L.triple b i hp ht hi (hs _ h0) (hs _ h2) h2 (hs _ he) he
  by_cases ht : ∃ i, 0 < i ∧ i < b ∧ X (p i)
  · obtain ⟨i,hi,hb',he⟩ := ht
    refine ⟨_,_,R.rotate b,R.wrap_gap (a := 0) hp hb ?_ ?_⟩
    · intro j hj hj'
      exact ⟨Nat.zero_le _,le_of_not_gt fun h => L.alternating i b j hi hb' h hj he h2 hj'⟩
    · intro j hj hj' hy'
      have := h j (by omega) hy'
      omega
  · refine ⟨p,b,R,⟨hp,hb,?_,?_⟩⟩
    · intro i hi he
      have := h i hi he
      omega
    · intro i hi he
      by_contra! hn
      exact ht ⟨i,by omega,hn.2,he⟩

end Tour

/-- Rotate to put a suitable endpoint at the first position. -/
theorem find_gap (S : Sphere T) (hX : Two X) (hY : Two Y)
    (hx : ∀ i, X i → T.Adj o i) (hy : ∀ i, Y i → T.Adj o i)
    (hl : ∀ p, Tour S o (nbr T o).card p → Y (p 0) → Clear p (nbr T o).card X Y) :
    ∃ p k, Tour S o (nbr T o).card p ∧ Gap p (nbr T o).card k X Y := by
  by_cases hs : ∀ i, Y i → X i
  · have hh := hY
    obtain ⟨i,_,hi,_,_⟩ := hh
    obtain ⟨p,R,e⟩ := Tour.start S (hy _ hi)
    have h0 : Y (p 0) := e.symm ▸ hi
    exact R.two_common hY hy hs h0 (hl p R h0)
  · push Not at hs
    obtain ⟨i,hi,hn⟩ := hs
    obtain ⟨p,R,e⟩ := Tour.start S (hy _ hi)
    exact R.separate hX hx (e.symm ▸ hn) (hl p R (e.symm ▸ hi))

end Wagner

end SimpleGraph.Contacts
