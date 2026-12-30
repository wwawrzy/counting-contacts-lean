/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Frame

/-!
# The edges complementary to a spanning tree give a dual tree

Apply the previously proved dual connectivity and edge count to individual
triangles with the constant vertex labelling. Euler's equation leaves exactly
the number of edges of a tree. We need only the resulting leaf property.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {R : Finset V}
  {x y z : V}

omit [Fintype V] in
theorem trivial_parts (h : T.Preconnected) [Nonempty V] : Parts T (fun _ => ()) := by
  apply parts_of_propagate
  · exact fun _ => ⟨Classical.choice ‹Nonempty V›, rfl⟩
  intro p u v _ hu step
  have hh := (reachable_iff_reflTransGen u v).mp (h u v)
  induction hh with
  | refl => exact hu
  | tail _ he ih => exact step _ _ rfl he ih

theorem internal_const (T : SimpleGraph V) :
    internal T (fun _ => ()) = ∑ x, (nbr T x).card := by
  have eq (x : V) : own T (fun _ => ()) univ x = nbr T x := by ext; simp
  simp only [internal, eq]

namespace Sphere

variable (S : Sphere T)

/-- Vertex set of the face incident to the given dart. -/
def tri (x y : V) : Finset V := {x, y, S.next x y}

theorem tri_turn (h : T.Adj x y) : S.tri x y = S.tri y (S.next x y) := by
  ext
  simp only [tri, S.face h, mem_insert, mem_singleton]
  tauto

theorem tri_other (hn : 4 ≤ Fintype.card V) (h : T.Adj x y) :
    S.tri x y ≠ S.tri y x := by
  intro e
  have hh : S.next x y ∈ S.tri y x := by rw [← e]; simp [tri]
  simp only [tri, mem_insert, mem_singleton] at hh
  exact S.distinct hn h ((hh.resolve_left (S.next_distinct h).2).resolve_left (S.next_distinct h).1)

/-- The faces across two successive edges of a triangle are distinct. -/
theorem neighbours_ne (hn : 4 ≤ Fintype.card V) (h : T.Adj x y) :
    S.tri y x ≠ S.tri (S.next x y) y := by
  intro e
  have hh : S.next x y ∈ S.tri y x := by rw [e]; simp [tri]
  simp only [tri, mem_insert, mem_singleton] at hh
  exact S.distinct hn h ((hh.resolve_left (S.next_distinct h).2).resolve_left (S.next_distinct h).1)

theorem face_count_lower (hn : 4 ≤ Fintype.card V) :
    (∑ x, (nbr T x).card) ≤ 3 * (regions T S.tri).card := by
  let f := fun _ : V => ()
  let tag := fun a : Finset V => (some (Sum.inr a) : Option (V ⊕ Finset V))
  have sub : S.pureCells f ⊆ (regions T S.tri).image tag := by
    intro c hc
    obtain ⟨⟨x, y⟩, hd, rfl⟩ := mem_image.mp hc
    have h := mem_rows.mp hd
    have hxy : T.Adj x y := by simpa [solid, f] using h
    exact mem_image.mpr ⟨_, mem_regions.mpr ⟨x, y, hxy, rfl⟩, (S.solid_cell h).symm⟩
  have hs := (S.pure_count f hn).trans (Nat.mul_le_mul_left 3
    ((card_le_card sub).trans card_image_le))
  have e (x : V) : S.solid f x = nbr T x := by ext; simp [solid, f]
  simpa only [e] using hs

/-- A face as a vertex of the dual graph. -/
def faceAt {x y : V} (h : T.Adj x y) : regions T S.tri := ⟨_, mem_regions.mpr ⟨x, y, h, rfl⟩⟩

/-- The dual graph of the edges complementary to a spanning tree. -/
def cotree (F : Forest T (fun _ => ()) R) : SimpleGraph (regions T S.tri) :=
  regionGraph F S.tri

theorem cotree_thin (hn : 4 ≤ Fintype.card V) (F : Forest T (fun _ => ()) R)
    (hr : R.card = 1) : Thin (S.cotree F) (fun _ => ()) := by
  have hc : (S.cotree F).Preconnected :=
    regionGraph_connected S F S.tri (fun h => S.tri_turn h)
  have he := S.face_count_lower hn
  have hsize := S.size
  have hpos : 0 < (regions T S.tri).card := by omega
  haveI : Nonempty ↥(regions T S.tri) := (card_pos.mp hpos).to_subtype
  have hh := regionGraph_count F S.tri (fun _ _ => rfl)
  change (rows (nbr (S.cotree F))).card + _ ≤ _ at hh
  rw [card_rows, internal_const] at hh
  have hs := card_sdiff_add_card_eq_card (subset_univ R)
  rw [card_univ, hr] at hs
  have P := trivial_parts hc
  have hl := internal_lower P
  apply thin_of_internal_eq P
  rw [internal_const, Fintype.card_coe, Fintype.card_unit] at hl ⊢
  omega

end Sphere

end SimpleGraph.Contacts
