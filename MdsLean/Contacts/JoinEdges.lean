/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.SmallWheel
import MdsLean.Contacts.WheelBorder

/-!
# Which edges are changed by joining the outer cycles

For a join we list the edges in the two old disks, the neighbors of
the two new vertices, and the sole direct edge between the old disks.
All descriptions refer to a single triangulated drawing.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelChain

open WheelPatch Puncture
open scoped RimVertices

variable {V M : Type} [Fintype V] [Fintype M] {G : SimpleGraph V} {U : SimpleGraph M}
  {u v : V} {B : Bisect G u v} {no : ¬ G.Adj B.a B.b}
  {f : Rest (none : Option V) → M} {g : WheelPatch.Nodes → M}
  (J : Sewn (B.opening no) patch f g U)
  (matchUp : ∀ i, f (B.boundary i) = g (site i))

/-- Exactly the operation in the two drawings. Here u and v are
the upper and lower ends of the first dashed edge. The two third
vertices x and y are B.b and vertex 1 of the small wheel.
The exterior vertex l B.a is omitted throughout. -/
structure JoinEdges (B : Bisect G u v) (U : SimpleGraph M) (l : V → M) (r : Fin 11 → M)
    (p s : M) : Prop where
  leftInj : Function.Injective l
  rightInj : Function.Injective r
  disjoint : ∀ i j, l i ≠ r j
  fresh : p ≠ s ∧ (∀ i, p ≠ l i ∧ s ≠ l i) ∧ (∀ j, p ≠ r j ∧ s ≠ r j)
  cover : ∀ w, (∃ i, l i = w) ∨ (∃ j, r j = w) ∨ w = p ∨ w = s
  left : ∀ i j, U.Adj (l i) (l j) ↔ G.Adj i j ∧ ¬ Flip.cut u v i j
  right : ∀ i j, U.Adj (r i) (r j) ↔
    Layers.valid12.graph.Adj i.castSucc j.castSucc ∧
      ¬ ((i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6))
  top : (nbr U p).erase (l B.a) = {l u, r 7, l B.b, r 1}
  bottom : (nbr U s).erase (l B.a) = {l v, r 6, l B.b, r 1}
  bridge : ∀ i, i ≠ B.a → ∀ j, U.Adj (l i) (r j) ↔ i = B.b ∧ j = 1

namespace Attachment

open SmallWheel

include J matchUp in
theorem one_bridge (i : V) (hi : i ≠ B.a) (j : Fin 11) :
    U.Adj (f (Bisect.kept i)) (g (placed j)) ↔ i = B.b ∧ j = 1 := by
  constructor
  · intro edge
    rcases J.adj.mp edge with ⟨a, b, _, hb, _⟩ | ⟨a, b, ha, hb, edge⟩
    · exact (interior (index j) (J.seam.on_right hb)).elim
    have eq := J.seam.right hb
    subst b
    obtain ⟨k, rfl⟩ := (port.boundary a).mp (J.seam.on_right ha.symm)
    have old := J.seam.left ((matchUp k).trans ha)
    have notz : k ≠ 1 := by
      rintro rfl
      exact hi (Bisect.kept_inj old).symm
    obtain ⟨rfl, hj⟩ := (SmallWheel.across j k notz).mp edge
    exact ⟨(Bisect.kept_inj old).symm, hj⟩
  rintro ⟨rfl, rfl⟩
  rw [show f (Bisect.kept B.b) = g (site 3) from matchUp 3]
  exact J.swap.edge ((SmallWheel.across 1 3 (by decide)).mpr ⟨rfl, rfl⟩)

include J matchUp in
theorem upper_neighbors (L : Layout J) :
    (nbr U (g (added 0))).erase (f (Bisect.kept B.a)) =
      {f (Bisect.kept u), g (placed 7), f (Bisect.kept B.b), g (placed 1)} := by
  rw [show f (Bisect.kept u) = g (site 0) from matchUp 0,
    show f (Bisect.kept B.a) = g (site 1) from matchUp 1,
    show f (Bisect.kept B.b) = g (site 3) from matchUp 3, L.fresh]
  change (([site 1, site 0, placed 7, site 3, placed 1] : List Nodes).toFinset.image g).erase _ = _
  have none : g (site 1) ∉ ({g (site 0), g (placed 7), g (site 3), g (placed 1)} : Finset M) := by
    simp only [mem_insert, mem_singleton, J.seam.right.eq_iff]
    decide
  simp only [List.toFinset_cons, List.toFinset_nil, image_insert, image_empty]
  exact erase_insert none

include J matchUp in
theorem lower_neighbors (L : Layout J) :
    (nbr U (g (added 1))).erase (f (Bisect.kept B.a)) =
      {f (Bisect.kept v), g (placed 6), f (Bisect.kept B.b), g (placed 1)} := by
  rw [show f (Bisect.kept v) = g (site 2) from matchUp 2,
    show f (Bisect.kept B.a) = g (site 1) from matchUp 1,
    show f (Bisect.kept B.b) = g (site 3) from matchUp 3, L.fresh]
  change (([site 1, placed 6, site 2, site 3, placed 1] : List Nodes).toFinset.image g).erase _ = _
  have none : g (site 1) ∉ ({g (site 2), g (placed 6), g (site 3), g (placed 1)} : Finset M) := by
    simp only [mem_insert, mem_singleton, J.seam.right.eq_iff]
    decide
  simp only [List.toFinset_cons, List.toFinset_nil, image_insert, image_empty]
  rw [insert_comm (g (placed 6)) (g (site 2))]
  exact erase_insert none

include J matchUp in
/-- Removing the two edges, connecting the upper and lower ends and
adding the bridge accounts for every edge of the resulting open drawing. -/
theorem join_edges (L : Layout J) :
    JoinEdges B U (fun i => f (Bisect.kept i)) (fun j => g (placed j))
      (g (added 0)) (g (added 1)) := by
  have separate (i : V) (j : Fin 13) : f (Bisect.kept i) ≠ g (added j) :=
    fun e => interior j (J.seam.on_right e)
  refine ⟨J.seam.left.comp Bisect.kept_inj, J.seam.right.comp SmallWheel.injective,
    fun i j => separate i (index j), ?_, ?_, L.old, ?_,
    upper_neighbors J matchUp L, lower_neighbors J matchUp L, one_bridge J matchUp⟩
  · exact ⟨J.seam.right.ne (by decide : added 0 ≠ added 1),
      fun i => ⟨(separate i 0).symm, (separate i 1).symm⟩,
      fun j => ⟨J.seam.right.ne (apart j).1, J.seam.right.ne (apart j).2⟩⟩
  · intro w
    rcases J.seam.cover w with ⟨t, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨i, rfl⟩ := Bisect.kept_all t
      exact .inl ⟨i, rfl⟩
    by_cases h : a ∈ patch.rim
    · obtain ⟨t, eq⟩ := (J.seam.range a).mp h
      obtain ⟨i, rfl⟩ := Bisect.kept_all t
      exact .inl ⟨i, eq.symm⟩
    obtain ⟨j, rfl⟩ := interior_iff a h
    rcases SmallWheel.split j with rfl | rfl | ⟨k, rfl⟩
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    exact .inr (.inl ⟨k, rfl⟩)
  intro i j
  exact J.swap.induced.trans (SmallWheel.removed i j)

end Attachment

end WheelChain

end SimpleGraph.Contacts
