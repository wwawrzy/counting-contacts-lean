/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Linkage
import MdsLean.Contacts.Bisect

/-!
# The other diagonal of a missing edge is absent in a 3-connected graph
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

omit [Fintype V] in
/-- A missing edge of G can be deleted from either end of a path. -/
theorem avoids_cut (h : ¬ G.Adj x y) (he : G.Adj i j) : ¬ Flip.cut x y i j := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h he
  · exact h he.symm

/-- Subdivide the edge xy. With the opposite diagonal ab present, a path
from x to y avoiding a,b would complete a model of K₅. -/
theorem diagonal_absent (B : Bisect T x y) (h : G ≤ T)
    (hg : Robust G 3) (hn : ¬ G.Adj x y) : ¬ T.Adj B.a B.b := by
  intro hab
  let R : Set V := {i | i ∉ ({B.a,B.b} : Finset V)}
  have hR : Linked G R := hg {B.a,B.b} (by simp [B.ab])
  have hx : x ∈ R := by simp [R,B.xa.ne,B.xb.ne]
  have hy : y ∈ R := by simp [R,B.ya.ne,B.yb.ne]
  have h0 : x ∈ R \ {y} := ⟨hx,B.edge.ne⟩
  let D := region G (R \ {y}) x
  let A := some '' D
  have ha : some B.a ∉ A := by
    rintro ⟨i,hi,e⟩
    obtain rfl := Option.some.inj e
    exact (region_sub h0 hi).1 (by simp)
  have hb : some B.b ∉ A := by
    rintro ⟨i,hi,e⟩
    obtain rfl := Option.some.inj e
    exact (region_sub h0 hi).1 (by simp)
  have hna : none ∉ A := by simp [A]
  have hny : some y ∉ A := by
    rintro ⟨i,hi,e⟩
    exact (region_sub h0 hi).2 (Option.some.inj e)
  have old {i j} (he : G.Adj i j) : B.graph.Adj (some i) (some j) :=
    B.old.mpr ⟨h he,avoids_cut hn he⟩
  have side {i j} (hi : i ≠ x) (hj : i ≠ y) (he : T.Adj i j) :
      B.graph.Adj (some i) (some j) :=
    B.old.mpr ⟨he,by simp [Flip.cut,hi,hj]⟩
  have hold : some x ∈ A := ⟨x,origin,rfl⟩
  have bag : Bag B.graph A :=
    ((region_linked (G := G) h0).image (fun _ _ _ _ he => old he)).bag hold
  obtain ⟨i,hi,hei⟩ := hR.exit hx hy B.edge.ne
  have ia : some i ∈ A := ⟨i,hi,rfl⟩
  have at_a {j} (he : T.Adj B.a j) := side B.xa.ne.symm B.ya.ne.symm he
  have at_b {j} (he : T.Adj B.b j) := side B.xb.ne.symm B.yb.ne.symm he
  exact no_five B.sphere.plane.isPlanar (single _ none) (single _ (some B.a))
    (single _ (some B.b)) (single _ (some y)) bag
    (pair (B.new_edge.mpr (by simp [B.mem]))) (pair (B.new_edge.mpr (by simp [B.mem])))
    (pair (B.new_edge.mpr (by simp [B.mem]))) (into hna hold B.first_edge.symm)
    (pair (at_a hab)) (pair (at_a B.ya.symm)) (into ha hold (at_a B.xa.symm))
    (pair (at_b B.yb.symm)) (into hb hold (at_b B.xb.symm)) (into hny ia (old hei).symm)

end Wagner

end SimpleGraph.Contacts
