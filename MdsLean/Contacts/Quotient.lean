/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Simplify
import MdsLean.Contacts.Cotree

/-!
# Connected quotients and induced subgraphs

Eliminate monochromatic edges one by one. A remaining bijection only
renames the vertices. The same theorem handles induced subgraphs by
growing a rooted forest outside the chosen vertex set.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {G : SimpleGraph V} {f : V → C}

/-- Failure of injectivity in a connected partition gives an edge inside a fibre. -/
theorem Parts.same_edge (P : Parts G f) (hn : ¬ Function.Injective f) :
    ∃ x y, G.Adj x y ∧ f x = f y := by
  by_contra! h
  apply hn
  intro i j e
  exact P.propagate (p := fun v => i = v) e rfl
    (fun u v eu he _ => (h u v he eu).elim)

variable [Fintype V] {x y : V}

/-- Explicit identification, retaining y as representative. -/
theorem join_pair (h : x ≠ y) :
    ∃ p : V → ↥(univ.erase x), Function.Surjective p ∧ Joins p x y ∧
      ∀ i, (p i).val = if i = x then y else i := by
  let p : V → ↥(univ.erase x) := fun i =>
    ⟨if i = x then y else i, by split <;> simp_all [Ne.symm h]⟩
  refine ⟨p, ?_, ?_, fun _ => rfl⟩
  · intro j
    have ne := (mem_erase.mp j.property).1
    exact ⟨j.val, Subtype.ext (if_neg ne)⟩
  · intro i j
    rw [Subtype.ext_iff]
    change (if i = x then y else i) = (if j = x then y else j) ↔ _
    unfold Flip.cut
    split <;> split <;> grind

/-- Each connected quotient with at least three vertices admits a completion
on precisely its quotient vertices. -/
theorem Sphere.quotient [Fintype C] {W : Type*} [Fintype W] {T : SimpleGraph W}
    (S : Sphere T) {p : W → C} (P : Parts T p) (hc : 3 ≤ Fintype.card C) :
    Fill (shrink T p) := by
  by_cases hin : Function.Injective p
  · exact ⟨_, le_rfl, ⟨S.rename ⟨hin, P.onto⟩⟩⟩
  obtain ⟨x, y, he, eq⟩ := P.same_edge hin
  obtain ⟨π, hπ, hk, hv⟩ := join_pair he.ne
  let g : ↥(univ.erase x) → C := fun a => p a.val
  have hh : ∀ i, g (π i) = p i := by
    intro i
    unfold g
    rw [hv]
    split
    · rename_i h
      rw [h, eq]
    · rfl
  have hP := P.shrink hπ hh
  have less := Fintype.card_le_of_surjective g hP.onto
  have hs : Fintype.card ↥(univ.erase x) + 1 = Fintype.card W := by
    rw [Fintype.card_coe, card_erase_add_one (mem_univ _), card_univ]
  let M : Merge T x y π := ⟨S, he, by omega, hk⟩
  obtain ⟨U, hu, ⟨S'⟩⟩ := M.fill hπ hs
  have fill := Sphere.quotient S' (hP.more hu) hc
  exact fill.mono ((shrink_twice hh).trans (shrink_mono hu g))
termination_by Fintype.card W
decreasing_by omega

theorem Sphere.induced {T : SimpleGraph V} (S : Sphere T)
    (A : Finset V) (ha : 3 ≤ A.card) : Fill (T.induce (A : Set V)) := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
  letI : Nonempty V := ⟨x⟩
  obtain ⟨F⟩ := (trivial_parts S.connected).forest (R := A) (by
    rintro ⟨⟩
    exact ⟨x, hx, rfl⟩)
  have h := S.quotient F.pieces (by rwa [Fintype.card_coe])
  refine h.mono ?_
  intro u v huv
  exact ⟨huv.ne, u.val, v.val, F.rep_root u, F.rep_root v, huv⟩

end SimpleGraph.Contacts
