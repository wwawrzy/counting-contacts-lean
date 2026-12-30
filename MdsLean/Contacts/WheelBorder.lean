/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.WheelRow

/-!
# Lemma 3.2. The boundary stays an induced cycle

Each boundary vertex sees two adjacent interior vertices. This
leaves room for only two neighbors on the outer cycle. We check
this invariant when the two outer cycles are joined.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace WheelChain

variable {V : Type} [Fintype V] {G : SimpleGraph V} {z i u v : V}

/-- Removing z and its neighbors leaves the row of wheels. -/
def InRow (G : SimpleGraph V) (z i : V) : Prop := i ≠ z ∧ ¬ G.Adj z i

/-- The vertex i is drawn next to the edge uv of the row. -/
def Beside (G : SimpleGraph V) (z i u v : V) : Prop :=
  InRow G z u ∧ InRow G z v ∧ G.Adj u v ∧ G.Adj i u ∧ G.Adj i v

structure Border (G : SimpleGraph V) (z : V) : Prop where
  degree : ∀ i, G.Adj z i → (nbr G i).card = 5
  side : ∀ i, G.Adj z i → ∃ u v, Beside G z i u v

namespace Border

/-- For one wheel the correspondence sends every rim edge to its
unique vertex on the surrounding cycle. -/
theorem first {c : V} {n : ℕ} {S : Sphere G} (W : SurroundedWheel S c z n) :
    Border G z := by
  constructor
  · intro i hi
    have ne : i ≠ c := fun e => W.layers.apart (e ▸ hi.symm)
    rw [W.degrees, if_neg (not_or.mpr ⟨ne, hi.ne.symm⟩)]
  intro i hi
  obtain ⟨u, hu, rfl⟩ := W.correspondence.2.2 (mem_nbr.mpr hi)
  have he := mem_nbr.mp hu
  have inside (v) (hv : G.Adj c v) : InRow G z v :=
    ⟨fun e => W.layers.apart (e ▸ hv), W.layers.disjoint _ hv⟩
  obtain ⟨a, b⟩ := S.rim_face he
  exact ⟨u, S.next c u, inside _ he, inside _ (S.first he), S.second he, a.symm, b.symm⟩

/-- The exterior vertex and the two ends are three different neighbors
off the surrounding cycle. -/
theorem off_cycle (B : Beside G z i u v) (hi : G.Adj z i) :
    ({z, u, v} : Finset V) ⊆ nbr G i ∧ Disjoint ({z, u, v} : Finset V) (nbr G z) ∧
      ({z, u, v} : Finset V).card = 3 := by
  obtain ⟨⟨uz, zu⟩, ⟨vz, zv⟩, uv, iu, iv⟩ := B
  refine ⟨insert_subset (mem_nbr.mpr hi.symm) (insert_subset (mem_nbr.mpr iu)
    (singleton_subset_iff.mpr (mem_nbr.mpr iv))), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro w hw h
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (mem_nbr.mp h).ne rfl
    · exact zu (mem_nbr.mp h)
    exact zv (mem_nbr.mp h)
  rw [card_insert_of_notMem (by simp [uz.symm, vz.symm]), card_pair uv.ne]

theorem cycle (H : Border G z) (S : Sphere G) (big : 4 ≤ Fintype.card V) :
    Puncture.Clean S z := by
  apply S.rim_of_budget big
  intro i hi
  obtain ⟨u, v, B⟩ := H.side i hi
  obtain ⟨sub, dis, card⟩ := off_cycle B hi
  refine ⟨{z,u,v}, sub, dis, ?_⟩
  rw [card, H.degree _ hi]

end Border

namespace WheelPatchStep

open WheelPatch

/-- Two panels stand at the bridge. Each other new panel stands at a
different edge of the new rim. -/
def ends (i : Fin 13) : Nodes × Nodes :=
  if i.val ≤ 1 then (site 3, rimAt 0)
  else (rimAt ⟨(i.val - 8) % 5, by omega⟩, rimAt ⟨(i.val - 8 + 1) % 5, by omega⟩)

theorem at_edge (i : Fin 13) (hi : graph.Adj (site 1) (added i)) :
    i ≠ 2 ∧ Beside graph (site 1) (added i) (ends i).1 (ends i).2 := by
  have check : ∀ j, (added j).val ∈ rings (site 1).val →
      j ≠ 2 ∧ ((ends j).1.val ≠ (site 1).val ∧ (ends j).1.val ∉ rings (site 1).val) ∧
        ((ends j).2.val ≠ (site 1).val ∧ (ends j).2.val ∉ rings (site 1).val) ∧
        (ends j).2.val ∈ rings (ends j).1.val ∧
        (ends j).1.val ∈ rings (added j).val ∧ (ends j).2.val ∈ rings (added j).val := by
    decide +kernel
  obtain ⟨hne, ⟨ha, ha'⟩, ⟨hb, hb'⟩, h⟩ := check i hi
  exact ⟨hne, ⟨fun e => ha (congrArg Subtype.val e), ha'⟩,
    ⟨fun e => hb (congrArg Subtype.val e), hb'⟩, h⟩

theorem on_cycle (i : Fin 13) :
    graph.Adj (site 1) (added i) ↔ i = 0 ∨ i = 1 ∨ 8 ≤ i.val :=
  (by decide : ∀ j, (added j).val ∈ rings (site 1).val ↔ j = 0 ∨ j = 1 ∨ 8 ≤ j.val) i

end WheelPatchStep

open WheelPatch Puncture
open scoped RimVertices

namespace Attachment

variable {M : Type} [Fintype M] {U : SimpleGraph M} {x y : V}
  {B : Bisect G x y} {no : ¬ G.Adj B.a B.b}
  {f : Rest (none : Option V) → M} {g : WheelPatch.Nodes → M}
  (J : Sewn (B.opening no) patch f g U)
  (matchUp : ∀ i, f (B.boundary i) = g (site i))

include J matchUp in
theorem kept_cycle (L : Layout J) (i : V) :
    U.Adj (nextEdge J).a (f (Bisect.kept i)) ↔ G.Adj B.a i := by
  rw [center J matchUp, L.old]
  exact and_iff_left_of_imp (fun _ => not_or.mpr
    ⟨fun h => B.xa.ne h.1.symm, fun h => B.ya.ne h.1.symm⟩)

include J matchUp in
theorem kept_row (L : Layout J) (i : V) :
    InRow U (nextEdge J).a (f (Bisect.kept i)) ↔ InRow G B.a i := by
  rw [InRow, kept_cycle J matchUp L, center J matchUp, InRow,
    ne_eq, J.seam.left.eq_iff, Bisect.kept_inj.eq_iff]

theorem kept_edge (L : Layout J) {p q : V} (row : InRow G B.a q) (e : G.Adj p q) :
    U.Adj (f (Bisect.kept p)) (f (Bisect.kept q)) :=
  (L.old p q).mpr ⟨e, not_or.mpr ⟨fun h => row.2 (h.2.symm ▸ B.ya.symm),
    fun h => row.2 (h.2.symm ▸ B.xa.symm)⟩⟩

include J matchUp in
/-- Each old panel still stands at exactly its old edge. -/
theorem kept_side (L : Layout J) {i u v : V} (side : Beside G B.a i u v) :
    Beside U (nextEdge J).a (f (Bisect.kept i)) (f (Bisect.kept u)) (f (Bisect.kept v)) :=
  ⟨(kept_row J matchUp L u).mpr side.1, (kept_row J matchUp L v).mpr side.2.1,
    kept_edge J L side.2.1 side.2.2.1, kept_edge J L side.1 side.2.2.2.1,
    kept_edge J L side.2.1 side.2.2.2.2⟩

/-- The two bridge panels and the five rim panels have the same edges
in the drawing as in the patch. -/
theorem added_side (i : Fin 13) (hi : U.Adj (nextEdge J).a (g (added i))) :
    i ≠ 2 ∧ Beside U (nextEdge J).a (g (added i))
      (g (WheelPatchStep.ends i).1) (g (WheelPatchStep.ends i).2) := by
  rw [nextA, J.swap.induced] at hi
  obtain ⟨hne, ⟨ne1, h1⟩, ⟨ne2, h2⟩, h3, h4, h5⟩ := WheelPatchStep.at_edge i hi
  rw [nextA]
  exact ⟨hne, ⟨J.seam.right.ne ne1, mt J.swap.induced.mp h1⟩,
    ⟨J.seam.right.ne ne2, mt J.swap.induced.mp h2⟩, J.swap.edge h3, J.swap.edge h4, J.swap.edge h5⟩

include J matchUp in
/-- At each step the old panels retain their degrees. There are exactly
seven new ones, two for the bridge and one for each of five rim edges. -/
theorem extend_border (L : Layout J) (H : Border G B.a) : Border U (nextEdge J).a := by
  have prop (w : M) (hw : U.Adj (nextEdge J).a w) :
      (nbr U w).card = 5 ∧ ∃ u v, Beside U (nextEdge J).a w u v := by
    have old (i : V) (he : U.Adj (nextEdge J).a (f (Bisect.kept i))) :
        (nbr U (f (Bisect.kept i))).card = 5 ∧
          ∃ u v, Beside U (nextEdge J).a (f (Bisect.kept i)) u v := by
      have hi := (kept_cycle J matchUp L i).mp he
      have ib : i ≠ B.b := fun e => no (e ▸ hi)
      obtain ⟨u, v, side⟩ := H.side i hi
      refine ⟨?_, _, _, kept_side J matchUp L side⟩
      rw [old_degree J matchUp, H.degree i hi, if_neg hi.ne.symm, if_neg ib]
    rcases J.seam.cover w with ⟨a, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨i, rfl⟩ := Bisect.kept_all a
      exact old i hw
    by_cases h : u ∈ patch.rim
    · obtain ⟨a, eq⟩ := (J.seam.range u).mp h
      obtain ⟨i, rfl⟩ := Bisect.kept_all a
      rw [eq] at hw ⊢
      exact old i hw
    obtain ⟨i, rfl⟩ := interior_iff u h
    obtain ⟨hne, side⟩ := added_side J i hw
    refine ⟨?_, _, _, side⟩
    rw [new_degree J L, if_neg hne]
  exact ⟨fun w hw => (prop w hw).1, fun w hw => (prop w hw).2⟩

end Attachment

end WheelChain

end SimpleGraph.Contacts
