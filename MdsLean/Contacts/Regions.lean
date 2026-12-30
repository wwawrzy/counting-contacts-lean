/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Dual

/-!
# Counting regions separated by edges inside parts

Label the two sides of each dart. If the label is constant around a face and
can change only across same-part edges, the number of labels minus one is at
most the number of same-part edges outside the forest. This is the tree count
on the dual graph after identifying equal labels.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C}

/-- Turn a family of finite rows into a set of ordered pairs. -/
def rows (D : V → Finset V) : Finset (V × V) :=
  univ.filter fun p => p.2 ∈ D p.1

@[simp] theorem mem_rows {D : V → Finset V} {x y : V} :
    (x, y) ∈ rows D ↔ y ∈ D x := by simp [rows]

theorem card_rows (D : V → Finset V) : (rows D).card = ∑ x, (D x).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  refine card_bij' (fun d _ => d.2) (fun y _ => (x, y)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp at h
    exact h.2 ▸ h.1
  · intro y h
    simp [h]
  · rintro ⟨u, v⟩ h
    simp at h
    simp [h.2]
  · exact fun _ _ => rfl

/-- All region labels that occur on actual darts. -/
def regions (T : SimpleGraph V) (b : V → V → C) : Finset C :=
  (rows (nbr T)).image fun d => b d.1 d.2

@[simp] theorem mem_regions {b : V → V → C} {c : C} :
    c ∈ regions T b ↔ ∃ x y, T.Adj x y ∧ b x y = c := by simp [regions, rows]

/-- A connected graph on any nonempty finite set has at least n − 1 edges.
The inequality is harmless also for an empty set. -/
theorem connected_size {H : SimpleGraph V} (h : H.Preconnected) :
    2 * Fintype.card V ≤ (rows (nbr H)).card + 2 := by
  by_cases hv : Nonempty V
  · let f₀ := fun _ : V => ()
    have P : Parts H f₀ := by
      apply parts_of_propagate
      · exact fun _ => ⟨Classical.choice hv, rfl⟩
      intro p x y _ hx step
      have hh := (reachable_iff_reflTransGen x y).mp (h x y)
      induction hh with
      | refl => exact hx
      | tail _ he ih => exact step _ _ rfl he (ih rfl)
    have hl := internal_lower P
    have e (x : V) : own H f₀ univ x = nbr H x := by ext; simp [f₀]
    rw [card_rows]
    simpa [internal, e] using hl
  · haveI : IsEmpty V := not_nonempty_iff.mp hv
    simp

variable {L : Type*} {R : Finset V}

/-- Dual adjacency of distinct labels across a non-forest edge. -/
def regionGraph (F : Forest T f R) (b : V → V → L) : SimpleGraph (regions T b) where
  Adj a c := a ≠ c ∧ ∃ x y, T.Adj x y ∧ y ∉ F.near x ∧ b x y = a.val ∧ b y x = c.val
  symm := by
    rintro a c ⟨h, x, y, he, hn, h1, h2⟩
    refine ⟨h.symm, y, x, he.symm, ?_, h2, h1⟩
    simpa only [F.mem_near, or_comm] using hn
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem regionGraph_connected (S : Sphere T) (F : Forest T f R) (b : V → V → L)
    (turn : ∀ {x y}, T.Adj x y → b x y = b y (S.next x y)) :
    (regionGraph F b).Preconnected := by
  intro a c
  let Q := regionGraph F b
  let p := fun x y => ∃ d : regions T b, b x y = d.val ∧ Q.Reachable a d
  have move {x y} (he : T.Adj x y) (hn : y ∉ F.near x) (h : p x y) : p y x := by
    obtain ⟨d, hd, hr⟩ := h
    let e : regions T b := ⟨b y x, mem_regions.mpr ⟨y, x, he.symm, rfl⟩⟩
    refine ⟨e, rfl, hr.trans ?_⟩
    by_cases hde : d = e
    · exact hde ▸ Reachable.rfl
    · exact Adj.reachable (G := Q) ⟨hde, x, y, he, hn, hd, rfl⟩
  have pass {x y} (he : T.Adj x y) (hn : y ∉ F.near x) : p x y ↔ p y x :=
    ⟨move he hn, move he.symm (by simpa only [F.mem_near, or_comm] using hn)⟩
  obtain ⟨x, y, hxy, ha⟩ := mem_regions.mp a.property
  obtain ⟨u, v, huv, hc⟩ := mem_regions.mp c.property
  have ht {i j} (h : T.Adj i j) : p i j ↔ p j (S.next i j) := by
    unfold p
    rw [turn h]
  obtain ⟨d, hd, hr⟩ := S.dual_connected F p ht pass hxy huv ⟨a, ha, Reachable.rfl⟩
  exact (show d = c from Subtype.ext (hd.symm.trans hc)) ▸ hr

/-- Distinct oriented adjacencies of regions use distinct same-part darts
outside the forest. -/
theorem regionGraph_count (F : Forest T f R) (b : V → V → L)
    (wall : ∀ {x y}, T.Adj x y → b x y ≠ b y x → f x = f y) :
    (rows (nbr (regionGraph F b))).card + 2 * (univ \ R).card ≤ internal T f := by
  let Q := regionGraph F b
  let A := rows (own T f univ)
  let B := rows F.near
  let proj := fun d : V × V => (b d.1 d.2, b d.2 d.1)
  let val := fun e : ↥(regions T b) × ↥(regions T b) => (e.1.val, e.2.val)
  have hv : Function.Injective val := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have sub : (rows (nbr Q)).image val ⊆ (A \ B).image proj := by
    intro w hw
    obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_image.mp hw
    obtain ⟨hne, x, y, he, hn, h1, h2⟩ := mem_nbr.mp (mem_rows.mp hac)
    have hne' : b x y ≠ b y x := fun e => hne (Subtype.ext (h1.symm.trans (e.trans h2)))
    have eq := wall he hne'
    refine mem_image.mpr ⟨(x, y), mem_sdiff.mpr ⟨?_, ?_⟩, Prod.ext h1 h2⟩
    · exact mem_rows.mpr (mem_own.mpr ⟨⟨mem_univ _, he⟩, eq.symm⟩)
    · exact fun h => hn (mem_rows.mp h)
  have hs : B ⊆ A := by
    rintro ⟨x, y⟩ hy
    exact mem_rows.mpr (F.near_sub _ (mem_rows.mp hy))
  have h := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ hv] at h
  have hc := card_sdiff_add_card_eq_card hs
  have ha : A.card = internal T f := card_rows _
  have hb : B.card = 2 * (univ \ R).card := (card_rows _).trans F.sum_near
  change (rows (nbr Q)).card + _ ≤ _
  omega

/-- Dual tree count, in directed edges. -/
theorem regions_bound [Fintype C] (P : Parts T f) (S : Sphere T) (b : V → V → L)
    (turn : ∀ {x y}, T.Adj x y → b x y = b y (S.next x y))
    (wall : ∀ {x y}, T.Adj x y → b x y ≠ b y x → f x = f y) :
    2 * (regions T b).card + 2 * Fintype.card V ≤ internal T f + 2 * Fintype.card C + 2 := by
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  have h := connected_size (regionGraph_connected S F b turn)
  rw [Fintype.card_coe] at h
  have h' := regionGraph_count F b wall
  have hh := card_sdiff_add_card_eq_card (subset_univ R)
  rw [hr, card_univ] at hh
  omega

end SimpleGraph.Contacts
