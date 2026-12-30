/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.LinkTour
import MdsLean.Contacts.StartArc

/-!
# Splitting off a prescribed interval of the link

A new vertex starts in the face at positions 0 and 1. Sliding the
moving end of the cut through t − 1 more faces leaves the endpoints
of the interval adjacent to both vertices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {p : ℕ → V} {B : SimpleGraph (Option V)}
  {D : Slide B (repeatAt id o) (some o) none}

/-- The two sides of the cut after reaching position t. -/
structure SplitAt (T : SimpleGraph V) (p : ℕ → V) (n t : ℕ)
    (D : Slide B (repeatAt id o) (some o) none) : Prop where
  moving : D.a = some (p t)
  fixed : D.b = some (p 0)
  first : ∀ i ≤ t, B.Adj none (some (p i))
  rest : ∀ i, t ≤ i → i < n → B.Adj (some o) (some (p i))
  ahead : ∀ i, t ≤ i → i < n → D.S.next (some o) (some (p i)) = some (p (i+1))
  kept : ∀ i j, i ≠ o → j ≠ o → T.Adj i j → B.Adj (some i) (some j)

variable (R : Tour S o n p)
include R in
theorem Tour.begin_split :
    ∃ (B : SimpleGraph (Option V)) (D : Slide B (repeatAt id o) (some o) none),
      SplitAt T p n 1 D := by
  let A : Tile T := ⟨S,o,p 0,R.edge⟩
  let h : A.Ready id := A.single_ready (fun _ e => e)
  have he : A.z = p 1 := R.next 0
  refine ⟨_,h.seed,⟨?_,h.base,?_,fun i _ _ => R.adj i,?_,fun _ _ _ _ he => he⟩⟩
  · exact congrArg some (A.bw_x.trans he)
  · intro i hi
    have hh : i = 0 ∨ i = 1 := by omega
    rcases hh with rfl|rfl
    · exact A.cy
    · rw [← he]; exact A.cz
  · intro i hi hn
    have hne : ¬ A.side o (p i) := by
      intro hh
      have hh' : p i = p 0 := hh.2.trans A.fw_x
      have := R.inj hn R.pos hh'
      omega
    exact (A.retained hne).trans (congrArg some (R.next i))

namespace SplitAt

variable (E : SplitAt T p n t D)
include E R

omit R in
theorem next_corner (ht : t < n) : D.w = some (p (t+1)) := by
  rw [Slide.w,E.moving,E.ahead t le_rfl ht]

theorem room (ht : t+1 < n) : D.Room := by
  have move := E.next_corner (by omega : t < n)
  unfold Slide.Room
  rw [move, E.fixed]
  refine ⟨?_, (R.adj _).ne.symm⟩
  intro eq
  have := R.inj ht R.pos (Option.some.inj eq)
  omega

omit E in
theorem later (h0 : 1 ≤ t) (ht : t < n) (hi : t < a) (ha : a ≤ n) : p a ≠ p t := by
  intro he
  by_cases hn : a = n
  · have hh := R.wrap 0
    rw [add_zero] at hh
    have := R.inj R.pos ht (hh.symm.trans (hn ▸ he))
    omega
  · have := R.inj (by omega : a < n) ht he
    omega

theorem advance (h0 : 1 ≤ t) (ht : t+1 < n) :
    SplitAt T p n (t+1) (D.advance (E.room R ht)) := by
  let h := E.room R ht
  have hn := E.next_corner (by omega : t < n)
  refine ⟨(D.left_step h).trans hn,(D.right_step h).trans E.fixed,?_,?_,?_,?_⟩
  · intro i hi
    apply (D.right h).mpr
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact .inr hn.symm
    · exact .inl (E.first _ (by omega))
  · intro i hi hh
    refine (D.left h).mpr ⟨E.rest _ (by omega) hh,?_⟩
    rw [E.moving]
    exact fun h => later R h0 (by omega) hi hh.le (Option.some.inj h)
  · intro i hi hh
    have h1 := (R.adj i).ne.symm
    have h2 := (R.adj (i+1)).ne.symm
    have h3 := later R h0 (by omega) (by omega : t < i+1) (by omega)
    exact (D.flip h).unchanged (E.rest _ (by omega) hh) (E.ahead _ (by omega) hh)
      (by simp [Flip.cut,h1,h2]) (by simp [Flip.cut,E.moving,h2,h3])
  · intro i j hi hj he
    exact (D.flip h).retained (E.kept i j hi hj he) (by simp [Flip.cut,hi,hj])

end SplitAt

include R in
theorem Tour.split (h1 : 1 ≤ k) (hk : k < n) :
    ∃ (B : SimpleGraph (Option V)) (D : Slide B (repeatAt id o) (some o) none),
      SplitAt T p n k D := by
  induction k, h1 using Nat.le_induction with
  | base => exact R.begin_split
  | succ k h ih =>
    obtain ⟨B,D,E⟩ := ih (by omega)
    exact ⟨_,_,E.advance R h hk⟩

end Wagner

end SimpleGraph.Contacts
