/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.OpenCone

/-!
# Verifying the rims of the wheels in Lemma 3.2

In a triangulation the neighbors of c come with a cyclic order.
To prove that this cycle is induced, it suffices to account for every
neighbor off the cycle. This leaves just the predecessor and successor.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} [Fintype V] {T : SimpleGraph V} {c z : V}

namespace Sphere

variable (S : Sphere T)

/-- A clean link is an induced cycle in the order around c. -/
theorem rim_of_budget (hn : 4 ≤ Fintype.card V)
    (budget : ∀ i, T.Adj c i → ∃ E : Finset V,
      E ⊆ nbr T i ∧ Disjoint E (nbr T c) ∧ (nbr T i).card ≤ E.card + 2) :
    Puncture.Clean S c := by
  intro i j hi hj he
  obtain ⟨E, sub, dis, bound⟩ := budget i hi
  let pair : Finset V := {S.next c i, S.next i c}
  have onRim : pair ⊆ nbr T c := insert_subset (mem_nbr.mpr (S.first hi))
    (singleton_subset_iff.mpr (mem_nbr.mpr (S.second hi.symm)))
  have atI : pair ⊆ nbr T i := insert_subset (mem_nbr.mpr (S.second hi))
    (singleton_subset_iff.mpr (mem_nbr.mpr (S.first hi.symm)))
  have eq : E ∪ pair = nbr T i := by
    refine eq_of_subset_of_card_le (union_subset sub atI) ?_
    rw [card_union_of_disjoint (dis.mono_right onRim), show pair.card = 2 from
      card_pair (S.distinct hn hi)]
    exact bound
  have mem := mem_nbr.mpr he
  rw [← eq, mem_union] at mem
  have pairMem := mem.resolve_left (fun h => Finset.disjoint_left.mp dis h (mem_nbr.mpr hj))
  simpa only [pair, mem_insert, mem_singleton] using pairMem

end Sphere

/-- Two nonadjacent centers of degree n in a graph of order n+2 are
adjacent to every other vertex. -/
theorem full_spokes {n : ℕ} (size : Fintype.card V = n + 2)
    (ne : c ≠ z) (apart : ¬ T.Adj c z) (degree : (nbr T c).card = n) :
    ∀ x, x ≠ c → x ≠ z → T.Adj c x := by
  have all : insert c (insert z (nbr T c)) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_insert_of_notMem (by simp [ne]), card_insert_of_notMem (by simpa using apart),
      degree, size]
  intro x hc hz
  have mem : x ∈ insert c (insert z (nbr T c)) := all.symm ▸ mem_univ x
  simpa only [mem_insert, hc, hz, false_or, mem_nbr] using mem

/-- If every other vertex is joined to both centers and has degree four,
then the rim has no chords. -/
theorem double_rim (S : Sphere T) (hn : 4 ≤ Fintype.card V)
    (ne : c ≠ z) (apart : ¬ T.Adj c z)
    (outer : ∀ x, x ≠ c → x ≠ z → T.Adj z x)
    (degree : ∀ x, x ≠ c → x ≠ z → (nbr T x).card = 4) :
    Puncture.Clean S c := by
  apply S.rim_of_budget hn
  intro i hi
  have hz : i ≠ z := fun e => apart (e ▸ hi)
  have he := outer i hi.ne.symm hz
  refine ⟨{c,z}, insert_subset (mem_nbr.mpr hi.symm)
    (singleton_subset_iff.mpr (mem_nbr.mpr he.symm)), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx h
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_nbr.mp h).ne rfl
    exact apart (mem_singleton.mp hx ▸ mem_nbr.mp h)
  rw [card_pair ne, degree i hi.ne.symm hz]

namespace Sphere

variable (S : Sphere T)

/-- The vertex in the other face of the rim edge starting at i. -/
def oppositeRim (c i : V) : V := S.next (S.next c i) i

theorem rim_face {i : V} (hi : T.Adj c i) :
    T.Adj i (S.oppositeRim c i) ∧ T.Adj (S.next c i) (S.oppositeRim c i) :=
  ⟨S.second (S.second hi).symm, S.first (S.second hi).symm⟩

/-- On a chordless rim of length at least four the vertex across a rim
edge cannot be a third vertex of the rim. Otherwise the link closes
after three steps. -/
theorem beyond_rim (clean : Puncture.Clean S c) (large : 4 ≤ (nbr T c).card)
    {i : V} (hi : T.Adj c i) : ¬ T.Adj c (S.oppositeRim c i) := by
  let j := S.next c i
  let w := S.oppositeRim c i
  intro hw
  obtain ⟨iw, jw⟩ := S.rim_face hi
  have hj : T.Adj c j := S.first hi
  have first : w = S.next i c := (clean i w hi hw iw).resolve_left jw.ne.symm
  have second : w = S.next c j := (clean j w hj hw jw).resolve_right (by
    intro e
    exact iw.ne (e.trans (S.back hi)).symm)
  have last : S.next c w = i := by rw [first, S.face hi.symm]
  have sub : nbr T c ⊆ {i, j, w} := by
    intro x hx
    refine S.around c (fun t => t ∈ ({i,j,w} : Finset V)) hi (mem_nbr.mp hx) (by simp) ?_
    intro t _ ht
    simp only [mem_insert, mem_singleton] at ht ⊢
    rcases ht with e | e | e
    · exact .inr (.inl (congrArg (S.next c) e))
    · exact .inr (.inr ((congrArg (S.next c) e).trans second.symm))
    exact .inl ((congrArg (S.next c) e).trans last)
  have bound : ({i,j,w} : Finset V).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  have := (card_le_card sub).trans bound
  omega

end Sphere

end SimpleGraph.Contacts
