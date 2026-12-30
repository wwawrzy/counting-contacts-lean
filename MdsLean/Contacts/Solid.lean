/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Cells

/-!
# Paying for the exceptional stars

A monochromatic region is charged by at most three darts, one per vertex of
the face. Exceptional stars contribute two units each. A spare exterior region
or the presence of two distinct stars absorbs the constant in the dual count.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {x y z : V}

namespace Sphere

variable (S : Sphere T)

/-- Darts whose incident face has a single label. -/
def solid (f : V → C) (x : V) : Finset V :=
  (nbr T x).filter fun y => f x = f y ∧ f y = f (S.next x y)

theorem solid_cell (h : y ∈ S.solid f x) :
    S.cell f x y = some (.inr {x, y, S.next x y}) := by
  simp [cell, (mem_filter.mp h).2]

theorem face_inj (hn : 4 ≤ Fintype.card V) (hy : T.Adj x y) (hz : T.Adj x z)
    (e : ({x, y, S.next x y} : Finset V) = {x, z, S.next x z}) : y = z := by
  by_contra h
  have h1 : z ∈ ({x, y, S.next x y} : Finset V) := by rw [e]; simp
  have h2 : y ∈ ({x, z, S.next x z} : Finset V) := by rw [← e]; simp
  simp only [mem_insert, mem_singleton] at h1 h2
  have ez := (h1.resolve_left hz.ne.symm).resolve_left (Ne.symm h)
  have ey := (h2.resolve_left hy.ne.symm).resolve_left h
  have h3 : S.next x (S.next x y) = y := by rw [← ez, ← ey]
  exact S.distinct hn hy (S.next_inj (S.first hy) (S.second hy.symm)
    (h3.trans (S.face hy.symm).symm))

/-- The labels of the monochromatic faces. -/
def pureCells (f : V → C) : Finset (Option (V ⊕ Finset V)) :=
  (rows (S.solid f)).image fun d => S.cell f d.1 d.2

theorem pure_sub (f : V → C) : S.pureCells f ⊆ regions T (S.cell f) := by
  intro c hc
  obtain ⟨⟨x, y⟩, hd, rfl⟩ := mem_image.mp hc
  exact mem_regions.mpr ⟨x, y, mem_nbr.mp (mem_filter.mp (mem_rows.mp hd)).1, rfl⟩

theorem pure_tag {l : Option (V ⊕ Finset V)} (h : l ∈ S.pureCells f) :
    ∃ a : Finset V, a.card ≤ 3 ∧ l = some (Sum.inr a) := by
  obtain ⟨⟨x, y⟩, hd, rfl⟩ := mem_image.mp h
  refine ⟨{x, y, S.next x y}, ?_, S.solid_cell (mem_rows.mp hd)⟩
  have a := card_insert_le x ({y, S.next x y} : Finset V)
  have b := card_insert_le y ({S.next x y} : Finset V)
  rw [card_singleton] at b
  omega

theorem pure_count (f : V → C) (hn : 4 ≤ Fintype.card V) :
    (∑ x, (S.solid f x).card) ≤ 3 * (S.pureCells f).card := by
  let U := rows (S.solid f)
  let code := fun d : V × V => S.cell f d.1 d.2
  have he : U.card = ∑ c ∈ S.pureCells f, (U.filter fun d => code d = c).card :=
    card_eq_sum_card_fiberwise (f := code) (fun _ h => mem_image_of_mem _ h)
  have bound (c) (hc : c ∈ S.pureCells f) : (U.filter fun d => code d = c).card ≤ 3 := by
    obtain ⟨a, ha, rfl⟩ := S.pure_tag hc
    let D := U.filter fun d => code d = some (Sum.inr a)
    have info {x y} (h : (x,y) ∈ D) :
        T.Adj x y ∧ ({x,y,S.next x y} : Finset V) = a := by
      obtain ⟨h1, h2⟩ := mem_filter.mp h
      have hy : y ∈ S.solid f x := mem_rows.mp h1
      refine ⟨mem_nbr.mp (mem_filter.mp hy).1, ?_⟩
      exact Sum.inr.inj (Option.some.inj ((S.solid_cell hy).symm.trans h2))
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) ha
    · rintro ⟨x, y⟩ h
      change x ∈ a
      rw [← (info h).2]
      simp
    · rintro ⟨x, y⟩ h ⟨u, v⟩ h' hx
      change x = u at hx
      subst u
      exact Prod.ext rfl (S.face_inj hn (info h).1 (info h').1
        ((info h).2.trans (info h').2.symm))
  rw [← card_rows, he]
  simpa [mul_comm] using sum_le_sum bound

end Sphere

namespace Sphere

variable (S : Sphere T)

/-- Charge all exceptional stars and all one-colour faces simultaneously. -/
theorem region_charges [Fintype C] (P : Parts T f) (hn : 4 ≤ Fintype.card V)
    (hq : 3 ≤ Fintype.card C) :
    (∑ x, (S.solid f x).card) + 2 * (singleLink T f).card + 4 ≤
      4 * (regions T (S.cell f)).card := by
  let tag := fun x : V => (some (Sum.inl x) : Option (V ⊕ Finset V))
  let A := S.pureCells f ∪ (singleLink T f).image tag
  have hd : Disjoint (S.pureCells f) ((singleLink T f).image tag) := by
    refine Finset.disjoint_left.mpr ?_
    intro c h1 h2
    obtain ⟨a, _, rfl⟩ := S.pure_tag h1
    obtain ⟨v, _, h⟩ := mem_image.mp h2
    simp [tag] at h
  have hc : A.card = (S.pureCells f).card + (singleLink T f).card := by
    have hi : Function.Injective tag := fun _ _ he => Sum.inl.inj (Option.some.inj he)
    exact (card_union_of_disjoint hd).trans (by rw [card_image_of_injective _ hi])
  have sub : A ⊆ regions T (S.cell f) := by
    refine union_subset (S.pure_sub f) ?_
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact S.single_present hn hx
  have hp := S.pure_count f hn
  by_cases h : (singleLink T f).card ≤ 1
  · have hn' : none ∉ A := by
      intro hh
      rcases mem_union.mp hh with h1 | h2
      · obtain ⟨_, _, he⟩ := S.pure_tag h1
        contradiction
      · obtain ⟨_, _, he⟩ := mem_image.mp h2
        contradiction
    have he := card_le_card (insert_subset (S.exterior P hn hq h) sub)
    rw [card_insert_of_notMem hn'] at he
    omega
  · have he := card_le_card sub
    omega

/-- Only the excess over a spanning forest pays these charges. -/
theorem excess_pays [Fintype C] (P : Parts T f) (hn : 4 ≤ Fintype.card V)
    (hq : 3 ≤ Fintype.card C) :
    (∑ x, (S.solid f x).card) + 2 * (singleLink T f).card + 4 * Fintype.card V ≤
      2 * internal T f + 4 * Fintype.card C := by
  have hc := S.region_charges P hn hq
  have he := regions_bound P S (S.cell f) (fun h => S.cell_turn f h) (fun h => S.cell_wall h)
  omega

end Sphere

end SimpleGraph.Contacts
