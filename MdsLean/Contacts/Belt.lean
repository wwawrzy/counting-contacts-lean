/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.FarCone

/-!
# Attaching an annulus and repeating it

Close the far end of an annulus with a temporary cone. Glue the near
end to a cap and remove the temporary cone. The former rim contributes
m high-degree vertices, while the new rim is reserved for the next step.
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

/-- A belt changes the boundary profile from P to Q. It increases the
interior order by w and the certified number of high vertices by a. -/
def Belt (r : ℕ) (P Q : Fin m → ℕ) (w a : ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (H : SimpleGraph Z) (B : Disk H) (y : Fin m → Z)
      (Y : Finset Z) (v : Z) (u : Fin m → Z) (rev : Bool),
    Port B false (complement r P) y ∧ ReadyInside B r Y ∧
    Fintype.card Z = w + m + 1 ∧ Y.card + m = a ∧ Pole H B.step rev Q v u ∧
    FarCone B v ∧ Remote H v Y ∧ 4 ≤ Fintype.card Z

/-- Certify a belt directly on a sphere with two separated cone points. -/
theorem Pole.belt {o v : W} {u : Fin m → W} {S : Sphere G}
    (L : Pole G S.next false (complement r P) o x) (R : Pole G S.next rev Q v u)
    (E : SeparatePoles G o v) (hn : 5 ≤ Fintype.card W)
    (hX : Remote G o X) (hY : Remote G v X) (hd : ∀ i ∈ X, r ≤ (nbr G i).card)
    (hw : Fintype.card W = w + m + 2) (ha : X.card + m = a) : Belt r P Q w a := by
  have hn' : 4 ≤ Fintype.card W := by omega
  let Y := X.subtype (fun i => i ≠ o)
  have hc : Y.card = X.card := by
    unfold Y
    rw [card_subtype,filter_true_of_mem (fun i hi => (hX i hi).1)]
  have hs := Puncture.order o
  refine ⟨_,inferInstance,_,L.disk hn',_,Y,E.centre,E.points R,rev,L.port hn',?_,
    by omega,by omega,E.carry R,⟨E.not_mem,fun _ h => E.away h⟩,?_,by omega⟩
  · intro i hi
    have hh : i.val ∈ X := mem_subtype.mp hi
    have hu : i ∉ Puncture.rim G o := fun h => (hX _ hh).2 (Puncture.mem.mp h)
    have he := Puncture.degree G i
    rw [if_neg hu,add_zero] at he
    exact ⟨hu,(hd _ hh).trans he.ge⟩
  · intro i hi
    have hh : i.val ∈ X := mem_subtype.mp hi
    exact ⟨fun h => (hY _ hh).1 (congrArg Subtype.val h),(hY _ hh).2⟩

theorem Cap.attach (L : Cap r true P w a) (R : Belt r P Q h b) : Cap r true Q (w + h) (a + b) := by
  obtain ⟨W, _, G, A, x, X, hl, hX, hw, hx⟩ := L
  obtain ⟨Z, _, H, B, y, Y, v, u, rev, hr, hY, hz, hy, hv, E, ht, h4⟩ := R
  obtain ⟨M, _, U, f, g, J, he⟩ := hl.glue hr
  obtain ⟨S,ho⟩ := (J.keep_pole E hv).orient
  have hs := J.seam.size
  rw [hl.length] at hs
  have hc := J.contributor_count hX hY
  rw [hl.length] at hc
  exact ho.cap (by omega) (J.remote E ht) (fun _ h => J.contributor_degree hl hr he hX hY h)
    (by omega) (by omega)

theorem Cap.repeat_belt (L : Cap r true P w a) (R : Belt r P P h b) (t : ℕ) :
    Cap r true P (w + t * h) (a + t * b) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc,← add_assoc]
    exact ih.attach R

end SimpleGraph.Contacts
