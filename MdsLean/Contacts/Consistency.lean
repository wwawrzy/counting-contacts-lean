/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Cotree

/-!
# Propagating the corner weights to all edges

If an edge disagrees with its reverse, another edge of the same triangle
must disagree. Starting with agreement on a spanning tree, any disagreement
would therefore induce a subgraph of minimum degree two in the complementary
dual tree.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {s : ℕ} {R : Finset V} {x y : V}

namespace Sphere

variable (S : Sphere T)

/-- A cotree edge between the two faces at a dart. -/
theorem across (hn : 4 ≤ Fintype.card V) (F : Forest T (fun _ => ()) R)
    (h : T.Adj x y) (hf : y ∉ F.near x) :
    (S.cotree F).Adj (S.faceAt h) (S.faceAt h.symm) :=
  ⟨fun e => S.tri_other hn h (congrArg Subtype.val e), x, y, h, hf, rfl, rfl⟩

/-- Eliminate an arbitrary symmetric obstruction supported off the tree when
no triangle has exactly one obstructed side. -/
theorem no_obstruction (hn : 4 ≤ Fintype.card V) (F : Forest T (fun _ => ()) R)
    (hr : R.card = 1) (bad : V → V → Prop)
    (sym : ∀ {i j}, bad i j → bad j i)
    (off : ∀ {i j}, bad i j → j ∉ F.near i)
    (two : ∀ {i j}, T.Adj i j → bad i j →
      bad j (S.next i j) ∨ bad (S.next i j) i)
    (h : T.Adj x y) : ¬ bad x y := by
  intro hb
  let A := univ.filter fun a : ↥(regions T S.tri) =>
    ∃ i j, T.Adj i j ∧ bad i j ∧ S.tri i j = a.val
  have mem {i j} (he : T.Adj i j) (b : bad i j) : S.faceAt he ∈ A :=
    mem_filter.mpr ⟨mem_univ _, i, j, he, b, rfl⟩
  obtain ⟨a, ha, hl⟩ := S.cotree_thin hn F hr A ⟨_, mem h hb⟩
  obtain ⟨_, i, j, he, b, eq⟩ := mem_filter.mp ha
  have near {u v} (hu : T.Adj u v) (bu : bad u v) (hu' : S.tri u v = a.val) :
      S.faceAt hu.symm ∈ own (S.cotree F) (fun _ => ()) A a := by
    have e : S.faceAt hu = a := Subtype.ext hu'
    have hh := S.across hn F hu (off bu)
    rw [e] at hh
    exact mem_own.mpr ⟨⟨mem _ (sym bu), hh⟩, rfl⟩
  have n1 := near he b eq
  have e2 := (S.tri_turn he).symm.trans eq
  have h2 := S.second he
  have h3 := (S.first he).symm
  have e3 := (S.tri_turn h2).symm.trans e2
  rw [S.face he] at e3
  rcases two he b with b2 | b3
  · have ee := card_le_one.mp hl _ n1 _ (near h2 b2 e2)
    exact S.neighbours_ne hn he (congrArg Subtype.val ee)
  · have ee := card_le_one.mp hl _ (near h3 b3 e3) _ n1
    have ne := S.neighbours_ne hn h3
    rw [S.back he] at ne
    exact ne (congrArg Subtype.val ee)

/-- A reverse-edge disagreement cannot occur alone in a triangle. -/
theorem second_conflict (h : ThreeSix T s) (F : Forest T (fun _ => ()) R)
    (he : T.Adj x y) (hb : S.frames h F y x ≠ (S.frames h F x y).flip) :
    S.frames h F (S.next x y) y ≠ (S.frames h F y (S.next x y)).flip ∨
    S.frames h F x (S.next x y) ≠ (S.frames h F (S.next x y) x).flip := by
  by_contra! hgood
  have hb' := S.frames_rot h F he
  have hc' := S.frames_rot h F (S.second he)
  have hd' := S.frames_rot h F (S.first he).symm
  rw [S.face he] at hc'
  rw [S.back he] at hd'
  have e := Frame.compatible (hd'.symm.trans hgood.1) (hb'.symm.trans hgood.2)
  exact hb (hc'.trans e)

include S in
/-- A global system of unit weights on the darts. -/
theorem consistent (h : ThreeSix T s) :
    ∃ g : V → V → Frame,
      (∀ i j, T.Adj i j → g i (S.next i j) = (g i j).rot) ∧
      (∀ i j, T.Adj i j → g j i = (g i j).flip) := by
  have hn : 4 ≤ Fintype.card V := by rw [h.size]; omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have P := trivial_parts S.connected
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  rw [Fintype.card_unit] at hr
  refine ⟨S.frames h F, fun _ _ he => S.frames_rot h F he, ?_⟩
  intro i j he
  let bad := fun i j => S.frames h F j i ≠ (S.frames h F i j).flip
  have sym {u v} (b : bad u v) : bad v u := by
    intro e
    exact b (by rw [e, Frame.flip_flip])
  exact not_ne_iff.mp (S.no_obstruction hn F hr bad sym
    (fun hb he' => hb (S.frames_tree h F he')) (fun hh => S.second_conflict h F hh) he)

end Sphere

end SimpleGraph.Contacts
