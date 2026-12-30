/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.EvenWheels
import MdsLean.Contacts.WheelChain

/-!
# The three figures in the proof of Lemma 3.2

In the first figure keep the same wheel of rim length six in both
panels. For the other two figures show one outer cycle, add the
exterior vertex, and check the join starting from two open copies
of the same wheel.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelFigures

/-- Both panels for r = 4. The two ends of the common edge have
degree six and the exterior vertex now has degree eight. -/
theorem wheels :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V) (B : Bisect G x y),
      DoubleWheel B 6 ∧ Fintype.card V = 8 ∧
      (∀ i, (nbr G i).card = if i = B.a ∨ i = B.b then 6 else 4) ∧
      ∃ (M : Type) (_ : Fintype M) (U : SimpleGraph M) (f : V → M) (g : Fin 6 → M),
        Sewn B.tile.disk second_wheel.disk f g U ∧ GluedWheels B f g U 6 ∧
        Fintype.card M = 11 ∧
        (∀ i, (nbr U (f i)).card = if i = B.a then 8 else
          if i = B.b ∨ i = x ∨ i = y then 6 else 4) ∧
        ∀ u, u ∉ second_wheel.disk.rim → (nbr U (g u)).card = 4 := by
  obtain ⟨V, _, G, x, y, B, W⟩ := double_wheel (n := 6) (by decide)
  refine ⟨V, inferInstance, G, x, y, B, W, W.size, ?_, ?_⟩
  · intro i
    split
    next h =>
      rcases h with rfl | rfl
      · exact W.centers.1
      · exact W.centers.2
    next h => exact W.four i (not_or.mp h).1 (not_or.mp h).2
  obtain ⟨M, _, U, f, g, J, _, _, _, glued, size, old, extra⟩ := two_wheels W
  refine ⟨M, inferInstance, U, f, g, J, glued, size, ?_, extra⟩
  intro i
  rw [old]
  by_cases a : i = B.a
  · rw [if_pos a, if_pos a]
  rw [if_neg a, if_neg a]
  by_cases b : i = B.b
  · rw [if_pos b, if_pos (.inl b)]
  simp only [b, false_or, if_false]

open WheelChain
open scoped RimVertices

/-- The drawing with one wheel. After adding z = 11, every vertex
of the outer cycle 6, ..., 10 has degree five instead of four. -/
theorem outer :
    OneWheel Layers.valid12.sphere 0 11 5 ∧
      (∀ i : Fin 11, before Layers.valid12.graph 11 i.castSucc =
        if 6 ≤ i.val then 4 else 5) ∧
      (∀ i : Fin 11, Layers.valid12.graph.Adj 11 i.castSucc ↔ 6 ≤ i.val) ∧
      ∀ i, (nbr Layers.valid12.graph i).card = 5 :=
  ⟨one_wheel (by decide) (by decide) SmallWheel.wheel, SmallWheel.degrees,
    SmallWheel.outer, SmallWheel.five⟩

/-- Use the very wheel in the first drawing. Reverse the order of its
two selected endpoints in the other copy, as in the two facing wheels. -/
theorem first_disk : Stage 5 0 SmallWheel.chosen := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [SmallWheel.exterior]
    exact outer.1.outer
  · rw [SmallWheel.exterior]
    exact Border.first SmallWheel.wheel
  · rw [SmallWheel.exterior]
    exact outer.1.count
  · rw [SmallWheel.exterior]
    exact SmallWheel.five _
  intro _
  rw [Fintype.card_fin]
  decide

/-- Adding z raises exactly the displayed boundary degrees. -/
theorem finish_degree {M : Type} [Fintype M] {U : SimpleGraph M} {z w : M} (i : Fin 11)
    (openDegree : before U z w = if i = 1 then 8 else if 6 ≤ i.val then 4 else 5)
    (on : U.Adj z w ↔ 6 ≤ i.val) : (nbr U w).card = if i = 1 then 8 else 5 := by
  by_cases h : 6 ≤ i.val
  · have ne : i ≠ 1 := by omega
    rw [← on_cycle (on.mpr h), openDegree, if_neg ne, if_pos h, if_neg ne]
  rw [← inside (mt on.mp h), openDegree, if_neg h]

/-- The open disks have 11 vertices each. After the join there are 24.
The two third vertices have degree eight. Every other old vertex keeps
its degree, and both new vertices have degree four. In the third
panel the twelve vertices of the cycle have gained z as a neighbor. -/
theorem joined :
    (∀ i : Fin 11, before Layers.valid12.graph 11 i.castSucc =
      if 6 ≤ i.val then 4 else 5) ∧
    ∃ (M : Type) (_ : Fintype M) (U : SimpleGraph M) (u v : M) (C : Bisect U u v)
      (l : Fin 12 → M) (r : Fin 11 → M) (p s : M),
      JoinCycles SmallWheel.chosen U l r p s C.a ∧ OuterCycle C.S C.a ∧
      Fintype.card (Puncture.Rest C.a) = 24 ∧ (nbr U C.a).card = 12 ∧
      (¬ U.Adj (l 6) (l 7) ∧ ¬ U.Adj (r 6) (r 7) ∧
        U.Adj p (l 6) ∧ U.Adj p (r 7) ∧ U.Adj s (l 7) ∧ U.Adj s (r 6)) ∧
      U.Adj (l 1) (r 1) ∧ before U C.a p = 4 ∧ before U C.a s = 4 ∧
      (∀ i : Fin 11, before U C.a (l i.castSucc) =
        if i = 1 then 8 else if 6 ≤ i.val then 4 else 5) ∧
      (∀ i, before U C.a (r i) = if i = 1 then 8 else if 6 ≤ i.val then 4 else 5) ∧
      Fintype.card M = 25 ∧ (nbr U p).card = 5 ∧ (nbr U s).card = 5 ∧
      (∀ i : Fin 11, (nbr U (l i.castSucc)).card = if i = 1 then 8 else 5) ∧
      ∀ i, (nbr U (r i)).card = if i = 1 then 8 else 5 := by
  obtain ⟨M, _, U, u, v, C, l, r, p, s, H, D⟩ := WheelChain.append first_disk
  have bridge := H.gains.1
  rw [SmallWheel.third] at bridge
  have left (i : Fin 11) : before U C.a (l i.castSucc) =
      if i = 1 then 8 else if 6 ≤ i.val then 4 else 5 := by
    have ne : i.castSucc ≠ SmallWheel.chosen.a := by
      rw [SmallWheel.exterior]
      exact (by decide : ∀ j : Fin 11, j.castSucc ≠ 11) i
    rw [H.old _ ne, SmallWheel.exterior, SmallWheel.third, SmallWheel.degrees]
    have eq : i.castSucc = 1 ↔ i = 1 := (by decide : ∀ j : Fin 11, j.castSucc = 1 ↔ j = 1) i
    simp only [eq]
    split_ifs <;> omega
  have right (i : Fin 11) : before U C.a (r i) =
      if i = 1 then 8 else if 6 ≤ i.val then 4 else 5 := by
    rw [H.small, SmallWheel.degrees]
    split_ifs <;> omega
  have size := Puncture.order C.a
  rw [D.size] at size
  refine ⟨outer.2.1, M, inferInstance, U, u, v, C, l, r, p, s, H, D.outer,
    D.size, D.length, H.ends, bridge, H.new.1, H.new.2, left, right, size.symm,
    ?_, ?_, ?_, fun i => finish_degree i (right i) (H.inserted i)⟩
  · rw [← on_cycle H.onCycle.1, H.new.1]
  · rw [← on_cycle H.onCycle.2, H.new.2]
  intro i
  apply finish_degree i (left i)
  rw [H.retained, SmallWheel.exterior, SmallWheel.outer]

end WheelFigures

end SimpleGraph.Contacts
