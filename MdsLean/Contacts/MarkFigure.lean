/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.RingCode
import MdsLean.Contacts.Marks

/-!
# The marks in Case 4 of Theorem 1.3

Begin with an eleven-cycle with one apex on each side. At each blue
rim vertex i, put seven successive vertices in the face bounded by i,
the other apex and the next rim vertex. At each step keep the subface
on the edge from i to the other apex. The added vertices have degree
three or four. This realizes the prescribed blue set without changing
any edge at x or either face in panel b.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Marking

open scoped Sym2

/-- The center x is 0. The eleven rim vertices u₀, …, u₁₀ are 1, …, 11.
The vertex u of the second panel is 12. Both panels use the same edge
between 10 and 11. -/
def rings (i : Fin 48) : List (Fin 48) :=
  (#v[
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [2, 0, 11, 12, 19, 18, 17, 16, 15, 14, 13],
    [3, 0, 1, 13, 12],
    [4, 0, 2, 12, 26, 25, 24, 23, 22, 21, 20],
    [5, 0, 3, 20, 12],
    [6, 0, 4, 12, 33, 32, 31, 30, 29, 28, 27],
    [7, 0, 5, 27, 12],
    [8, 0, 6, 12, 40, 39, 38, 37, 36, 35, 34],
    [9, 0, 7, 34, 12],
    [10, 0, 8, 12, 47, 46, 45, 44, 43, 42, 41],
    [11, 0, 9, 41, 12],
    [1, 0, 10, 12],
    [11, 10, 41, 42, 43, 44, 45, 46, 47, 9, 8, 34, 35, 36, 37, 38, 39, 40, 7, 6,
     27, 28, 29, 30, 31, 32, 33, 5, 4, 20, 21, 22, 23, 24, 25, 26, 3, 2, 13, 14,
     15, 16, 17, 18, 19, 1],
    [1, 14, 12, 2],
    [1, 15, 12, 13],
    [1, 16, 12, 14],
    [1, 17, 12, 15],
    [1, 18, 12, 16],
    [1, 19, 12, 17],
    [1, 12, 18],
    [3, 21, 12, 4],
    [3, 22, 12, 20],
    [3, 23, 12, 21],
    [3, 24, 12, 22],
    [3, 25, 12, 23],
    [3, 26, 12, 24],
    [3, 12, 25],
    [5, 28, 12, 6],
    [5, 29, 12, 27],
    [5, 30, 12, 28],
    [5, 31, 12, 29],
    [5, 32, 12, 30],
    [5, 33, 12, 31],
    [5, 12, 32],
    [7, 35, 12, 8],
    [7, 36, 12, 34],
    [7, 37, 12, 35],
    [7, 38, 12, 36],
    [7, 39, 12, 37],
    [7, 40, 12, 38],
    [7, 12, 39],
    [9, 42, 12, 10],
    [9, 43, 12, 41],
    [9, 44, 12, 42],
    [9, 45, 12, 43],
    [9, 46, 12, 44],
    [9, 47, 12, 45],
    [9, 12, 46]] : Vector (List (Fin 48)) 48).get i

-- The certificate checks all 276 darts of this triangulation in the kernel.
set_option maxHeartbeats 1600000 in
theorem valid : RingCode.Valid rings := by decide +kernel

/-- The blue vertices, including u on the other side of the rim. -/
def X : Finset (Fin 48) := {0, 1, 3, 5, 7, 9, 12}

/-- In the singleton partition the blue vertices are exactly the vertices
with at least eleven contacts. -/
theorem blue : heavy valid.graph id 11 = X := by
  have check : ∀ i, 11 ≤ (rings i).length ↔ i ∈ X := by decide +kernel
  ext i
  rw [mem_heavy, k_id, valid.degree]
  exact check i

theorem spokes : withinSet valid.graph X 0 = {1, 3, 5, 7, 9} := by
  have check : ∀ i, (i ∈ X ∧ i ∈ rings 0) ↔ i ∈ ({1, 3, 5, 7, 9} : Finset (Fin 48)) := by
    decide +kernel
  ext i
  rw [mem_within, valid.edge]
  exact check i

/-- Membership in the two sets of marks, without making any choice
of an implementation of decidable equality on the vertex set. -/
theorem mark_iff {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T)
    (A : Finset V) (x : V) (e : Sym2 V) :
    e ∈ S.marks A x ↔ (∃ i ∈ withinSet T A x, s(x, i) = e) ∨
      ∃ i, (T.Adj x i ∧ i ∉ A ∧ S.next x i ∉ A) ∧ s(i, S.next x i) = e := by
  simp only [Sphere.marks, mem_union, mem_image, Sphere.corners, mem_filter, mem_nbr, mem_compl]

/-- Exactly one consecutive pair at x has both ends outside X. -/
theorem opposite (i : Fin 48) :
    (valid.graph.Adj 0 i ∧ i ∉ X ∧ valid.sphere.next 0 i ∉ X) ↔ i = 10 := by
  have check : ∀ i, (i ∈ rings 0 ∧ i ∉ X ∧ RingCode.next rings 0 i ∉ X) ↔ i = 10 := by
    decide +kernel
  exact check i

/-- The five spokes and the opposite edge of the shaded face. -/
def markedEdges : Finset (Sym2 (Fin 48)) :=
  {s(0, 1), s(0, 3), s(0, 5), s(0, 7), s(0, 9), s(10, 11)}

theorem exact_marks : valid.sphere.marks X 0 = markedEdges := by
  ext e
  rw [mark_iff, spokes]
  have next : valid.sphere.next 0 10 = 11 := by rfl
  simp only [opposite, mem_insert, mem_singleton, or_and_right, exists_or, exists_eq_left,
    next, markedEdges, eq_comm (a := e)]
  tauto

theorem six : (valid.sphere.marks X 0).card = 6 := by
  have lower := valid.sphere.six_marks X 0 (by rw [valid.degree]; decide +kernel)
  have size : markedEdges.card ≤ 6 := by decide +kernel
  exact le_antisymm (exact_marks ▸ size) lower

/-- At the other apex the opposite edge of the shaded face is the
same edge, now encountered in the reverse direction. -/
theorem other : s(10, 11) ∈ valid.sphere.marks X 12 := by
  have edge : valid.graph.Adj 12 11 := valid.edge.mpr (by decide +kernel)
  have marked := valid.sphere.covers_face X edge
  have swap : valid.sphere.faceMark X 12 11 = s(10, 11) := by
    rw [Sphere.faceMark, if_neg (by decide +kernel : (11 : Fin 48) ∉ X)]
    have next : valid.sphere.next 12 11 = 10 := by rfl
    rw [next, if_neg (by decide +kernel : (10 : Fin 48) ∉ X)]
    exact Sym2.eq_swap
  rwa [swap] at marked

theorem at_most_two {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T)
    (A : Finset V) (e : Sym2 V) (B : Finset V)
    (mem : ∀ v, v ∈ B ↔ v ∈ A ∧ e ∈ S.marks A v) : B.card ≤ 2 := by
  have same : B = A.filter fun v => e ∈ S.marks A v := by
    ext v
    rw [mem_filter]
    exact mem v
  rw [same]
  exact S.mark_bound A e

/-- The edge of panel b is marked by exactly x and u. -/
theorem shared :
    (X.filter fun v => s(10, 11) ∈ valid.sphere.marks X v) = {0, 12} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨by decide +kernel, by rw [exact_marks]; decide +kernel⟩
    · rw [mem_singleton.mp hv]
      exact mem_filter.mpr ⟨by decide +kernel, other⟩
  · rw [card_pair (by decide : (0 : Fin 48) ≠ 12)]
    exact at_most_two valid.sphere X s(10, 11) _ fun _ => mem_filter

end Diagram.Marking

end SimpleGraph.Contacts
