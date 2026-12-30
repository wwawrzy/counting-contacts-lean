/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.OuterCycle

/-!
# One wheel with its outer cycle

The order of the new vertices is the order of the edges of the rim.
Before joining the exterior vertex z, the vertices of the outer cycle
have degree four.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelChain

open Puncture
open scoped RimVertices

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c z : V} {S : Sphere G} {n : ℕ}

/-- The wheel before and after the vertices on the outer cycle are
added. The correspondence starts at the initial end of a rim edge. -/
structure OneWheel (S : Sphere G) (c z : V) (n : ℕ) : Prop where
  wheel : SurroundedWheel S c z n
  center : before G z c = n
  three : ∀ i, G.Adj c i → (nbr G i \ nbr G z).card = 3
  two : ∀ i, G.Adj c i → (nbr G i ∩ nbr G z).card = 2
  five : ∀ i, G.Adj c i → before G z i = 5
  ends : ∀ i, G.Adj c i → G.Adj i (S.oppositeRim c i) ∧
    G.Adj (S.next c i) (S.oppositeRim c i)
  consecutive : ∀ i, G.Adj c i →
    G.Adj (S.oppositeRim c i) (S.oppositeRim c (S.next c i))
  outer : OuterCycle S z
  count : Fintype.card (Rest z) = (n + 1) + n
  multiple : 6 ∣ 2 * n + 2

namespace OneWheel

variable (W : SurroundedWheel S c z n)
include W

theorem rim_degrees (i : V) (hi : G.Adj c i) : (nbr G i).card = 5 := by
  have ne : i ≠ z := fun e => W.layers.apart (e ▸ hi)
  rw [W.degrees, if_neg (not_or.mpr ⟨hi.ne.symm, ne⟩)]

/-- Besides the two neighbors on the rim and the center, each vertex
gains the new vertices at the ends of its two incident rim edges. -/
theorem rim_count (hn : 5 ≤ n) (i : V) (hi : G.Adj c i) :
    (nbr G i \ nbr G z).card = 3 ∧ (nbr G i ∩ nbr G z).card = 2 ∧ before G z i = 5 := by
  have size := W.size
  have degree := rim_degrees W i hi
  have upper := W.layers.swap.two_left S (by omega) hi degree
  obtain ⟨p, q, ne, zp, zq, ip, iq⟩ := W.layers.inner _ hi
  have sub : ({p, q} : Finset V) ⊆ nbr G i ∩ nbr G z :=
    insert_subset (mem_inter.mpr ⟨mem_nbr.mpr ip, mem_nbr.mpr zp⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr iq, mem_nbr.mpr zq⟩))
  have lower := card_le_card sub
  rw [card_pair ne] at lower
  have total := card_sdiff_add_card_inter (nbr G i) (nbr G z)
  rw [inside (W.layers.disjoint i hi)]
  exact ⟨by omega, le_antisymm upper lower, degree⟩

/-- Two consecutive edges of the rim give consecutive vertices of
the outer cycle. Look at the cyclic order around their common end. -/
theorem consecutive_panels (hn : 5 ≤ n) (i : V) (hi : G.Adj c i) :
    G.Adj (S.oppositeRim c i) (S.oppositeRim c (S.next c i)) := by
  let v := S.next c i
  let j := S.next c v
  let p := S.oppositeRim c i
  let q := S.oppositeRim c v
  have cv : G.Adj c v := S.first hi
  have cj : G.Adj c j := S.first cv
  have vi : G.Adj v i := (S.second hi).symm
  have vj : G.Adj v j := S.second cv
  have vp : G.Adj v p := (S.rim_face hi).2
  have vq : G.Adj v q := (S.rim_face cv).1
  have zp : G.Adj z p := mem_nbr.mp (W.correspondence.1 (mem_nbr.mpr hi))
  have zq : G.Adj z q := mem_nbr.mp (W.correspondence.1 (mem_nbr.mpr cv))
  have pq : p ≠ q := fun e =>
    vi.ne (W.correspondence.2.1 (mem_nbr.mpr hi) (mem_nbr.mpr cv) e).symm
  have pair : ({p, q} : Finset V) = nbr G v ∩ nbr G z := by
    refine eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨mem_nbr.mpr vp, mem_nbr.mpr zp⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr vq, mem_nbr.mpr zq⟩))) ?_
    rw [(rim_count W hn v cv).2.1, card_pair pq]
  let w := S.next v p
  have vw : G.Adj v w := S.first vp
  have pc : p ≠ c := fun e => W.layers.apart (e ▸ zp.symm)
  have wc : w ≠ c := fun e =>
    W.layers.disjoint j cj ((S.next_inj vp vj (e.trans (S.face cv).symm)) ▸ zp)
  have wz : w ≠ z := fun e => W.layers.disjoint v cv (e ▸ vw.symm)
  have zw : G.Adj z w := by
    rcases W.cover w wc wz with cw | zw
    · rcases W.rim v w cv cw vw with e | e
      · exact (pq (S.next_inj vp vq (e.trans (S.face vj.symm).symm))).elim
      exact (pc (S.next_inj vp cv.symm e)).elim
    exact zw
  have mem := mem_inter.mpr ⟨mem_nbr.mpr vw, mem_nbr.mpr zw⟩
  rw [← pair, mem_insert, mem_singleton] at mem
  have eq := mem.resolve_left (S.second vp).ne.symm
  change G.Adj p q
  rw [← eq]
  exact S.second vp

end OneWheel

/-- The drawing of a wheel with an outer cycle has n + 1 vertices
in the wheel and n more on the cycle. Adding z gives a multiple of six. -/
theorem one_wheel (hn : 5 ≤ n) (mod : n % 3 = 2) (W : SurroundedWheel S c z n) :
    OneWheel S c z n := by
  have center : before G z c = n := by
    rw [inside (fun h => W.layers.apart h.symm), W.degrees, if_pos (.inl rfl)]
  have rim := OneWheel.rim_count W hn
  have ends := fun i (h : G.Adj c i) => S.rim_face h
  have consecutive := OneWheel.consecutive_panels W hn
  have size := W.size
  have length : (nbr G z).card = n := by rw [W.degrees, if_pos (.inr rfl)]
  have four (i) (hi : G.Adj z i) : before G z i = 4 := by
    have ne : i ≠ c := fun e => W.layers.apart (e ▸ hi.symm)
    have h := on_cycle hi
    rw [W.degrees, if_neg (not_or.mpr ⟨ne, hi.ne.symm⟩)] at h
    omega
  have inner (i) (hi : i ≠ z) (off : ¬ G.Adj z i) : before G z i % 3 = 2 := by
    rw [inside off, W.degrees]
    split <;> omega
  have cycle : OuterCycle S z :=
    ⟨by omega, W.outside, fun _ _ => inner_face W.outside (by omega), four, inner⟩
  have count := Puncture.order z
  exact ⟨W, center, fun i h => (rim i h).1, fun i h => (rim i h).2.1,
    fun i h => (rim i h).2.2, ends, consecutive, cycle, by omega, by omega⟩

end WheelChain

end SimpleGraph.Contacts
