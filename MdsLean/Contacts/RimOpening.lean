/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.WheelSteps
import MdsLean.Contacts.RimVertices

/-!
# Lemma 3.2. Open a place for a further wheel

At an edge xy of the surrounding cycle, the two incident triangles have
third vertices z and b, where b lies on the rim and z is the exterior
vertex. Remove xy. The resulting disk has boundary x, z, y, b. We form it
by subdividing xy and puncturing at the new vertex.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Bisect

open Puncture
open scoped RimVertices

variable {V : Type} [Fintype V] {T : SimpleGraph V} {x y : V}
  (B : Bisect T x y)

/-- The old vertices of the drawing after the subdivision point is removed. -/
def kept (v : V) : Rest (none : Option V) := ⟨some v, Option.some_ne_none _⟩

omit [Fintype V] in
theorem kept_all (i : Rest (none : Option V)) : ∃ v, kept v = i := by
  rcases i with ⟨_ | v, h⟩
  · exact (h rfl).elim
  exact ⟨v, rfl⟩

omit [Fintype V] in
theorem kept_inj : Function.Injective (kept (V := V)) :=
  fun _ _ h => Option.some.inj (congrArg Subtype.val h)

/-- The two pairs of opposite boundary vertices are nonadjacent. -/
theorem clear (no : ¬ T.Adj B.a B.b) : Clean B.sphere none := by
  have na : B.sphere.next none (some B.a) = some x := by
    have h := B.sphere.face B.first_edge
    rwa [B.first_left] at h
  have nb : B.sphere.next none (some B.b) = some y := by
    have h := B.sphere.face B.second_edge.symm
    rwa [B.second_right] at h
  have an : B.sphere.next (some B.a) none = some y := by
    have h := B.sphere.back B.second_edge
    rwa [B.second_left] at h
  have bn : B.sphere.next (some B.b) none = some x := by
    have h := B.sphere.back B.first_edge.symm
    rwa [B.first_right] at h
  rintro (_ | i) (_ | j) hi hj he
  · exact (B.graph.irrefl hi).elim
  · exact (B.graph.irrefl hi).elim
  · exact (B.graph.irrefl hj).elim
  obtain ⟨edge, keep⟩ := B.old.mp he
  rcases B.mem.mp (B.new_edge.mp hi) with rfl | rfl | rfl | rfl <;>
    rcases B.mem.mp (B.new_edge.mp hj) with rfl | rfl | rfl | rfl
  · exact (edge.ne rfl).elim
  · exact (keep (.inl ⟨rfl, rfl⟩)).elim
  · exact .inr B.first_left.symm
  · exact .inl B.first_right.symm
  · exact (keep (.inr ⟨rfl, rfl⟩)).elim
  · exact (edge.ne rfl).elim
  · exact .inl B.second_left.symm
  · exact .inr B.second_right.symm
  · exact .inl na.symm
  · exact .inr an.symm
  · exact (edge.ne rfl).elim
  · exact (no edge).elim
  · exact .inr bn.symm
  · exact .inl nb.symm
  · exact (no edge.symm).elim
  exact (edge.ne rfl).elim

def opening (no : ¬ T.Adj B.a B.b) : Disk (Puncture.graph B.graph none) :=
  disk B.sphere none (by
    have := (B.card.symm.le.trans (card_le_univ B.quad))
    rw [Fintype.card_option]
    omega) (B.clear no)

def boundary (j : Fin 4) : Rest (none : Option V) :=
  kept ((#v[x, B.a, y, B.b] : Vector _ 4).get j)

theorem boundary_mem (no : ¬ T.Adj B.a B.b) (v : V) :
    kept v ∈ (B.opening no).rim ↔ v ∈ B.quad := by
  rw [show (B.opening no).rim = rim B.graph none from rfl, Puncture.mem]
  exact B.new_edge

/-- Label the rim in the order opposite to the patch to be inserted. -/
theorem opening_port (no : ¬ T.Adj B.a B.b) :
    Port (B.opening no) true (fun _ => 0) B.boundary where
  inj := by
    intro i j h
    have h' := kept_inj h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (B.edge.ne h').elim
      | exact (B.edge.ne h'.symm).elim
      | exact (B.xa.ne h').elim
      | exact (B.xa.ne h'.symm).elim
      | exact (B.xb.ne h').elim
      | exact (B.xb.ne h'.symm).elim
      | exact (B.ya.ne h').elim
      | exact (B.ya.ne h'.symm).elim
      | exact (B.yb.ne h').elim
      | exact (B.yb.ne h'.symm).elim
      | exact (B.ab h').elim
      | exact (B.ab h'.symm).elim
  boundary i := by
    obtain ⟨v, rfl⟩ := kept_all i
    rw [B.boundary_mem, B.mem]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
    rintro ⟨j, h⟩
    have eq := kept_inj h
    fin_cases j
    exacts [.inl eq.symm, .inr (.inr (.inl eq.symm)), .inr (.inl eq.symm), .inr (.inr (.inr eq.symm))]
  turn j := by
    have left := B.sphere.back B.second_edge
    have right := B.sphere.back B.first_edge.symm
    rw [B.second_left] at left
    rw [B.first_right] at right
    have eq : B.sphere.next (B.boundary j).val none = (B.boundary (j + 1)).val := by
      fin_cases j
      exacts [B.first_left, left, B.second_right, right]
    change keep (B.boundary j) (B.sphere.next (B.boundary j).val none) = B.boundary (j + 1)
    rw [eq, keep_val]
  degree _ := Nat.zero_le _

/-- Exactly the endpoints of xy lose one neighbor in the disk. -/
theorem opening_degree (i : V) :
    (nbr (Puncture.graph B.graph none) (kept i)).card + (if i = x ∨ i = y then 1 else 0) =
      (nbr T i).card := by
  have h := Puncture.degree B.graph (kept i)
  rw [show (kept i).val = some i from rfl, B.old_degree] at h
  have mem : kept i ∈ rim B.graph none ↔ i = x ∨ i = y ∨ i = B.a ∨ i = B.b :=
    by rw [Puncture.mem]; exact B.new_edge.trans B.mem
  simp only [mem] at h
  have := B.xa.ne
  have := B.xb.ne
  have := B.ya.ne
  have := B.yb.ne
  split_ifs at h ⊢ <;> grind

end Bisect

end SimpleGraph.Contacts
