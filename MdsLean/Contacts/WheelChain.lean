/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.OuterStep

/-!
# Lemma 3.2. Repeat a join and then close the last outer cycle

The first disk has n + 1 vertices in the wheel and n on the
outer cycle. Adding a small wheel gives six more in the wheel,
five on its outer cycle and two between the two disks. Only at
the end do we add z and count the vertices of the triangulation.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelChain

open Puncture
open scoped RimVertices

/-- After b joins we have one open disk. The first rim has length n.
No closing vertex is counted in the disk. -/
structure Stage (n b : ℕ) {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    (B : Bisect G u v) : Prop where
  outer : OuterCycle B.S B.a
  border : Border G B.a
  size : Fintype.card (Rest B.a) = (n + 1) + n + 13 * b
  length : (nbr G B.a).card = n + 7 * b
  first : b = 0 → 6 ∣ Fintype.card V

/-- First draw one wheel and place a vertex at each edge of its rim. -/
theorem single {n : ℕ} (hn : 5 ≤ n) (mod : n % 3 = 2) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u v : V) (B : Bisect G u v),
      Stage n 0 B := by
  obtain ⟨V, _, G, a, b, u, v, c, z, P, W⟩ := WheelStrip.surrounded hn
  have H := one_wheel hn mod W
  have diff : z ≠ b := by
    have := P.distinct
    simp at this
    grind
  let B : Bisect G u v := ⟨P.S, P.uv, by rw [P.outward, P.back]; exact diff⟩
  have ba : B.a = z := P.outward
  have order := W.size
  have first := H.multiple
  refine ⟨V, inferInstance, G, u, v, B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ba]
    exact H.outer
  · rw [ba]
    exact Border.first W
  · rw [ba, H.count, Nat.mul_zero, add_zero]
  · rw [ba, W.degrees, if_pos (.inr rfl), Nat.mul_zero, add_zero]
  · intro _
    rwa [order]

/-- Add one small wheel, retaining the actual join so both drawings
and the change at every vertex can be inspected. -/
theorem append {n b : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    {B : Bisect G u v} (D : Stage n b B) :
    ∃ (M : Type) (_ : Fintype M) (U : SimpleGraph M) (i j : M) (C : Bisect U i j)
      (l : V → M) (r : Fin 11 → M) (p s : M),
      JoinCycles B U l r p s C.a ∧ Stage n (b + 1) C := by
  have no : ¬ G.Adj B.a B.b :=
    D.outer.face v u B.ya.symm B.xa.symm B.edge.symm B.ab.symm
  obtain ⟨M, _, U, f, g, J, matchUp⟩ := (B.opening_port no).glue WheelPatch.port
  have L := Attachment.layout J
  have joined := Attachment.join_cycles J matchUp D.outer L
  have border := Attachment.extend_border J matchUp L D.border
  have length := joined.length
  have big := D.outer.length
  have bound := card_le_univ (nbr U (Attachment.nextEdge J).a)
  have simple := border.cycle J.sphere (by omega)
  have outer := joined.again simple
  refine ⟨M, inferInstance, U, _, _, Attachment.nextEdge J, _, _, _, _, joined,
    outer, border, ?_, ?_, ?_⟩
  · rw [joined.count, D.size]
    omega
  · rw [length, D.length]
    omega
  exact fun h => (Nat.succ_ne_zero _ h).elim

/-- Repeat the operation on the new outer cycle b times. -/
theorem repeat_joins {n : ℕ} (hn : 5 ≤ n) (mod : n % 3 = 2) (b : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u v : V) (B : Bisect G u v),
      Stage n b B := by
  induction b with
  | zero => exact single hn mod
  | succ b ih =>
    obtain ⟨V, _, G, u, v, B, D⟩ := ih
    obtain ⟨M, _, U, i, j, C, _, _, _, _, _, next⟩ := append D
    exact ⟨M, inferInstance, U, i, j, C, next⟩

/-- Add z outside and join it to the whole outer cycle. Each boundary
degree increases from four to five. All other old degrees stay fixed. -/
theorem close_drawing {n : ℕ} (hn : 5 ≤ n) (mod : n % 3 = 2) (b : ℕ) :
    WheelChain (2 * n + 2 + 13 * b) (n + 7 * b) := by
  obtain ⟨V, _, G, u, v, B, D⟩ := repeat_joins hn mod b
  have degree := D.outer.close
  have vertices := Puncture.order B.a
  rw [D.size] at vertices
  exact ⟨V, inferInstance, G, u, v, B,
    D.outer.face v u B.ya.symm B.xa.symm B.edge.symm B.ab.symm, by omega, D.length, degree⟩

/-- Write q = 6k + b with b at most five, then take n = 3k − 1 − 6b. -/
theorem all_orders {q : ℕ} (hq : 72 ≤ q) : ∃ d, WheelChain q d := by
  let k := q / 6
  let b := q % 6
  have divide : q = 6 * k + b := by unfold k b; omega
  have large : 12 ≤ k := by unfold k; omega
  have small : b ≤ 5 := by unfold b; omega
  let n := 3 * k - 1 - 6 * b
  have mod : n % 3 = 2 := by unfold n; omega
  have enough : 5 ≤ n := by unfold n; omega
  have order : 2 * n + 2 + 13 * b = q := by unfold n; omega
  have H := close_drawing enough mod b
  rw [order] at H
  exact ⟨_, H⟩

end WheelChain

end SimpleGraph.Contacts
