/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.OneWheel
import MdsLean.Contacts.JoinEdges

/-!
# Joining two outer cycles

Select the triangular faces at the two dashed edges, remove the
edges and join their endpoints in pairs using two new vertices.
Finally join the two third vertices to each other and to both new
vertices. We calculate the degrees before closing the resulting disk.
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

/-- The two dashed edges and their third vertices come from the old
disks. Boundary membership and degree changes refer to the open disks.
The common label for the *future* exterior vertex is t. -/
structure JoinCycles (B : Bisect G u v) (U : SimpleGraph M) (l : V → M) (r : Fin 11 → M)
    (p s t : M) : Prop where
  first : OuterCycle B.S B.a
  second : OneWheel Layers.valid12.sphere 0 11 5
  dashed : B.S.next v u = B.b ∧ ¬ G.Adj B.a B.b ∧
    SmallWheel.chosen.a = 11 ∧ SmallWheel.chosen.b = 1
  edges : JoinEdges B U l r p s
  cap : t = l B.a
  retained : ∀ i, U.Adj t (l i) ↔ G.Adj B.a i
  inserted : ∀ j, U.Adj t (r j) ↔ 6 ≤ j.val
  onCycle : U.Adj t p ∧ U.Adj t s
  old : ∀ i, i ≠ B.a →
    before U t (l i) = before G B.a i + if i = B.b then 3 else 0
  small : ∀ j, before U t (r j) = before Layers.valid12.graph 11 j.castSucc +
    if j = 1 then 3 else 0
  new : before U t p = 4 ∧ before U t s = 4
  length : (nbr U t).card = (nbr G B.a).card + 5 + 2
  count : Fintype.card (Rest t) = Fintype.card (Rest B.a) + (6 + 5 + 2)

namespace Attachment

open SmallWheel

include J matchUp in
/-- The first disk loses its chosen edge. Each endpoint gains one
new neighbor, and the third vertex x gains three. -/
theorem first_changes (L : Layout J) (i : V) (hi : i ≠ B.a) :
    before U (nextEdge J).a (f (Bisect.kept i)) =
      before G B.a i + if i = B.b then 3 else 0 := by
  have count := old_degree J matchUp i
  rw [if_neg hi] at count
  by_cases h : G.Adj B.a i
  · have old := on_cycle h
    have now := on_cycle ((kept_cycle J matchUp L i).mpr h)
    omega
  rw [inside (mt (kept_cycle J matchUp L i).mp h), inside h, count]

theorem second_cycle (j : Fin 11) : U.Adj (nextEdge J).a (g (placed j)) ↔ 6 ≤ j.val := by
  rw [nextA, J.swap.induced, SmallWheel.boundary, SmallWheel.outer]

/-- At the second wheel both ends of its removed edge keep degree
four. Only the third vertex y gains three neighbors. -/
theorem second_changes (L : Layout J) (j : Fin 11) :
    before U (nextEdge J).a (g (placed j)) =
      before Layers.valid12.graph 11 j.castSucc + if j = 1 then 3 else 0 := by
  have count := new_degree J L (index j)
  change (nbr U (g (placed j))).card = _ at count
  simp only [SmallWheel.gained] at count
  rw [SmallWheel.degrees]
  by_cases h : 6 ≤ j.val
  · have now := on_cycle ((second_cycle J j).mpr h)
    have ne : j ≠ 1 := by omega
    rw [if_neg ne] at count
    rw [if_pos h, if_neg ne]
    omega
  rw [inside (mt (second_cycle J j).mp h), if_neg h, count]
  split <;> rfl

theorem two_new (L : Layout J) (i : Fin 13) (hi : i = 0 ∨ i = 1) :
    U.Adj (nextEdge J).a (g (added i)) ∧ before U (nextEdge J).a (g (added i)) = 4 := by
  have on : U.Adj (nextEdge J).a (g (added i)) := by
    rw [nextA, J.swap.induced, WheelPatchStep.on_cycle]
    exact hi.imp_right Or.inl
  have count := new_degree J L i
  rw [if_neg (by omega)] at count
  have gain := on_cycle on
  exact ⟨on, by omega⟩

include J matchUp in
/-- Join the two outer cycles. The small wheel and its cycle give
eleven vertices, and the upper and lower connections give two more. -/
theorem join_cycles (H : OuterCycle B.S B.a) (L : Layout J) :
    JoinCycles B U (fun i => f (Bisect.kept i)) (fun j => g (placed j))
      (g (added 0)) (g (added 1)) (nextEdge J).a := by
  have wheel := one_wheel (by decide) (by decide) SmallWheel.wheel
  have left := H.face v u B.ya.symm B.xa.symm B.edge.symm B.ab.symm
  have right := SmallWheel.third
  have edges := join_edges J matchUp L
  have upper := two_new J L 0 (.inl rfl)
  have lower := two_new J L 1 (.inr rfl)
  refine ⟨H, wheel, ⟨rfl, left, SmallWheel.exterior, right⟩, edges,
    center J matchUp, kept_cycle J matchUp L, second_cycle J, ⟨upper.1, lower.1⟩,
    first_changes J matchUp L, second_changes J L, ⟨upper.2, lower.2⟩, ?_, ?_⟩
  · rw [center J matchUp, old_degree J matchUp, if_pos rfl]
  have card := J.seam.size
  rw [(B.opening_port no).length, WheelPatch.size] at card
  have old := Puncture.order (none : Option V)
  rw [Fintype.card_option] at old
  have first := Puncture.order B.a
  have now := Puncture.order (nextEdge J).a
  omega

end Attachment

end WheelChain

end SimpleGraph.Contacts
