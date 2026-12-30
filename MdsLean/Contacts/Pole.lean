/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Port

/-!
# Encoding a boundary by a cone point

We specify the cycle on a link by indices. The extra incident edge to
the cone point is included in each degree test. Removing it recovers
the boundary data for a disk.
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

variable {o : W} {n : W → W → W}

/-- A cone with a specified cyclically ordered, chordless link. -/
structure Pole (G : SimpleGraph W) (n : W → W → W) (rev : Bool) (P : Fin m → ℕ)
    (o : W) (x : Fin m → W) : Prop where
  inj : Function.Injective x
  boundary : ∀ i, G.Adj o i ↔ ∃ j, x j = i
  turn : ∀ j, (if rev then n (x j) o else n o (x j)) = x (j + 1)
  clean : ∀ i j, G.Adj o i → G.Adj o j → G.Adj i j → j = n o i ∨ j = n i o
  degree : ∀ j, P j + 1 ≤ (nbr G (x j)).card

/-- The selected vertices lie off the closed star of o. -/
def Remote (G : SimpleGraph W) (o : W) (X : Finset W) :=
  ∀ i ∈ X, i ≠ o ∧ ¬ G.Adj o i

namespace Pole

variable (D : Pole G n rev P o x)

include D in
theorem edge (j : Fin m) : G.Adj o (x j) := (D.boundary _).mpr ⟨_,rfl⟩

def points (D : Pole G n rev P o x) (j : Fin m) : Puncture.Rest o :=
  ⟨x j,(D.edge j).ne.symm⟩

theorem points_inj (D : Pole G n rev P o x) : Function.Injective D.points :=
  fun _ _ h => D.inj (congrArg Subtype.val h)

variable {S : Sphere G} (L : Pole G S.next rev P o x)

def disk (L : Pole G S.next rev P o x) (hn : 4 ≤ Fintype.card W) :=
  Puncture.disk S o hn L.clean

theorem port (hn : 4 ≤ Fintype.card W) : Port (L.disk hn) rev P L.points where
  inj := L.points_inj
  boundary := by
    intro i
    change i ∈ Puncture.rim G o ↔ _
    rw [Puncture.mem,L.boundary]
    exact exists_congr fun j => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  turn := by
    intro j
    have hh : L.points j ∈ Puncture.rim G o := Puncture.mem.mpr (L.edge j)
    have ht := L.turn j
    apply Subtype.ext
    split
    · next hr =>
        rw [if_pos hr] at ht
        exact (Puncture.val_bw S hh).trans ht
    · next hr =>
        rw [if_neg hr] at ht
        exact (Puncture.val_fw S hh).trans ht
  degree := by
    intro j
    have hh := Puncture.degree G (L.points j)
    rw [if_pos (Puncture.mem.mpr (L.edge j) : L.points j ∈ Puncture.rim G o)] at hh
    exact Nat.le_of_succ_le_succ ((L.degree j).trans hh.ge)

theorem open_inside (hn : 4 ≤ Fintype.card W) (hX : Remote G o X)
    (hd : ∀ i ∈ X, r ≤ (nbr G i).card) :
    ∃ Y, ReadyInside (L.disk hn) r Y ∧ Y.card = X.card := by
  refine ⟨X.subtype (fun i => i ≠ o),?_,?_⟩
  · intro i hi
    have hh : i.val ∈ X := mem_subtype.mp hi
    have hu : i ∉ Puncture.rim G o := fun h => (hX _ hh).2 (Puncture.mem.mp h)
    have he := Puncture.degree G i
    rw [if_neg hu,add_zero] at he
    exact ⟨hu,(hd _ hh).trans he.ge⟩
  · rw [card_subtype,filter_true_of_mem (fun i hi => (hX i hi).1)]

theorem cap (L : Pole G S.next rev P o x) (hn : 4 ≤ Fintype.card W)
    (hX : Remote G o X) (hd : ∀ i ∈ X, r ≤ (nbr G i).card)
    (hw : Fintype.card W = w + m + 1) (hx : X.card = a) : Cap r rev P w a := by
  obtain ⟨Y,hY,hy⟩ := L.open_inside hn hX hd
  refine ⟨_,inferInstance,_,_,_,Y,L.port hn,hY,?_,hy.trans hx⟩
  exact Nat.add_right_cancel ((Puncture.order o).trans hw)

end Pole

end SimpleGraph.Contacts
