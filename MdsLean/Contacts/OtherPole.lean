/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Pole

/-!
# Keeping a second cone when the first one is opened

The centres are nonadjacent and their links are disjoint. The cyclic
order, the degrees around the other centre, and the absence of chords
survive the deletion.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z M : Type} [Fintype W] [Fintype Z] [Fintype M]
  {G : SimpleGraph W} {H : SimpleGraph Z} {U : SimpleGraph M}
  {A : Disk G} {B : Disk H} {f : W → M} {g : Z → M}
  {m : ℕ} [NeZero m] {P Q : Fin m → ℕ} {x : Fin m → W} {y : Fin m → Z}
  {X : Finset W} {Y : Finset Z} {r a b w h : ℕ} {rev : Bool}

variable {o v : W} {u : Fin m → W} {S : Sphere G} {b₁ b₂ : Bool}

/-- The two closed stars do not intersect. -/
def SeparatePoles (G : SimpleGraph W) (o v : W) : Prop :=
  v ≠ o ∧ ¬ G.Adj o v ∧ ∀ i, G.Adj v i → ¬ G.Adj o i

namespace SeparatePoles

variable (E : SeparatePoles G o v)

/-- The second centre as a vertex of the open disk. -/
def centre (E : SeparatePoles G o v) : Puncture.Rest o := ⟨v,E.1⟩

omit [Fintype W] in
theorem ne (E : SeparatePoles G o v) {i : W} (h : G.Adj v i) : i ≠ o :=
  fun e => E.2.1 (e ▸ h.symm)

def points (E : SeparatePoles G o v) (R : Pole G S.next b₂ Q v u) (j : Fin m) :
    Puncture.Rest o := ⟨u j,E.ne (R.edge j)⟩

theorem not_mem (E : SeparatePoles G o v) : E.centre ∉ Puncture.rim G o :=
  fun h => E.2.1 (Puncture.mem.mp h)

theorem away (E : SeparatePoles G o v) {j : Puncture.Rest o}
    (h : (Puncture.graph G o).Adj E.centre j) : j ∉ Puncture.rim G o :=
  fun hj => E.2.2 _ h (Puncture.mem.mp hj)

theorem retain_step (i j : Puncture.Rest o) (hh : S.next i.val j.val ≠ o) :
    (Puncture.step S i j).val = S.next i.val j.val := Puncture.val_keep _ hh

theorem carry (E : SeparatePoles G o v) (R : Pole G S.next b₂ Q v u) :
    Pole (Puncture.graph G o) (Puncture.step S) b₂ Q E.centre (E.points R) where
  inj := fun _ _ he => R.inj (congrArg Subtype.val he)
  boundary := by
    intro i
    change G.Adj v i.val ↔ _
    rw [R.boundary]
    exact exists_congr fun j => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  turn := by
    intro j
    apply Subtype.ext
    have hh := R.turn j
    split
    · next hb =>
        rw [if_pos hb] at hh
        exact (retain_step _ _ (E.ne (S.second (R.edge j).symm))).trans hh
    · next hb =>
        rw [if_neg hb] at hh
        exact (retain_step _ _ (E.ne (S.first (R.edge j)))).trans hh
  clean := by
    intro i j hi hj he
    have hi' : G.Adj v i.val := hi
    rcases R.clean i.val j.val hi hj he with h|h
    · exact .inl (Subtype.ext (h.trans (retain_step E.centre i (E.ne (S.first hi'))).symm))
    · exact .inr (Subtype.ext (h.trans (retain_step i E.centre (E.ne (S.second hi'.symm))).symm))
  degree := by
    intro j
    have hh := Puncture.degree G (E.points R j)
    rw [if_neg (E.away (j := E.points R j) (R.edge j)),add_zero] at hh
    exact (R.degree j).trans hh.ge

end SeparatePoles

end SimpleGraph.Contacts
