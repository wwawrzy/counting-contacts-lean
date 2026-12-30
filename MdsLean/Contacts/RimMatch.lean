/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Surrounded

/-!
# One vertex next to each rim edge

For each directed rim edge, take the third vertex of the opposite face.
It lies on the outer cycle. Such a vertex has exactly two neighbors on
the rim, so it cannot be assigned to different edges. The two cycles have
the same length, hence every vertex on the outer cycle occurs.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} [Fintype V] {T : SimpleGraph V} {c z : V}

namespace WheelLayers

variable (L : WheelLayers T c z) (S : Sphere T)
include L S

/-- The two neighbors of w in the rotation around z, and z itself,
leave at most two places for neighbors on the wheel. -/
theorem two_left (hn : 4 ≤ Fintype.card V) {w : V} (hw : T.Adj z w)
    (degree : (nbr T w).card = 5) : (nbr T w ∩ nbr T c).card ≤ 2 := by
  let E : Finset V := {z, S.next z w, S.next w z}
  have sub : E ⊆ nbr T w := insert_subset (mem_nbr.mpr hw.symm)
    (insert_subset (mem_nbr.mpr (S.second hw)) (singleton_subset_iff.mpr (mem_nbr.mpr (S.first hw.symm))))
  have dis : Disjoint E (nbr T w ∩ nbr T c) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    have hc := mem_nbr.mp (mem_inter.mp h).2
    simp only [E, mem_insert, mem_singleton] at hx
    rcases hx with e | e | e
    · exact L.apart (e ▸ hc)
    · exact L.disjoint _ (e ▸ hc) (S.first hw)
    exact L.disjoint _ (e ▸ hc) (S.second hw.symm)
  have size : E.card = 3 := by
    rw [show E = {z, S.next z w, S.next w z} from rfl, card_insert_of_notMem,
      card_pair (S.distinct hn hw)]
    simp [(S.first hw).ne, (S.second hw.symm).ne]
  have bound := card_le_card (union_subset sub
    (show nbr T w ∩ nbr T c ⊆ nbr T w from inter_subset_left))
  rw [card_union_of_disjoint dis, size, degree] at bound
  omega

/-- The map from the starting vertex of an oriented rim edge to its
opposite face vertex is a bijection between the two cycles. -/
theorem edge_bijection {n : ℕ} (hn : 5 ≤ n) (ne : c ≠ z) (order : Fintype.card V = 2 * n + 2)
    (left : (nbr T c).card = n) (right : (nbr T z).card = n)
    (five : ∀ i, T.Adj z i → (nbr T i).card = 5) (clean : Puncture.Clean S c) :
    Set.BijOn (S.oppositeRim c) (nbr T c) (nbr T z) := by
  have large : 4 ≤ Fintype.card V := by omega
  have across (i : V) (hi : T.Adj c i) : T.Adj z (S.oppositeRim c i) := by
    have e := (S.rim_face hi).1
    have hc : S.oppositeRim c i ≠ c :=
      fun e => S.distinct large (S.second hi).symm (e.trans (S.face hi).symm)
    have hz : S.oppositeRim c i ≠ z := fun eq => L.disjoint i hi (eq ▸ e.symm)
    exact (L.cover ne order left right _ hc hz).resolve_left (S.beyond_rim clean (by omega) hi)
  have inj : Set.InjOn (S.oppositeRim c) (nbr T c) := by
    intro i hi j hj eq
    have ci := mem_nbr.mp hi
    have cj := mem_nbr.mp hj
    let w := S.oppositeRim c i
    have zw : T.Adj z w := across i ci
    have two := L.two_left S large zw (five _ zw)
    obtain ⟨iw, nw⟩ := S.rim_face ci
    have sub : ({i, S.next c i} : Finset V) ⊆ nbr T w ∩ nbr T c :=
      insert_subset (mem_inter.mpr ⟨mem_nbr.mpr iw.symm, hi⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr nw.symm, mem_nbr.mpr (S.first ci)⟩))
    have pair := eq_of_subset_of_card_le sub (two.trans_eq (card_pair (S.second ci).ne).symm)
    have other := S.rim_face cj
    rw [← eq] at other
    have h1 := mem_inter.mpr ⟨mem_nbr.mpr other.1.symm, hj⟩
    have h2 := mem_inter.mpr ⟨mem_nbr.mpr other.2.symm, mem_nbr.mpr (S.first cj)⟩
    change j ∈ nbr T w ∩ nbr T c at h1
    change S.next c j ∈ nbr T w ∩ nbr T c at h2
    rw [← pair, mem_insert, mem_singleton] at h1 h2
    rcases h1 with h | h
    · exact h.symm
    have step : S.next c j = i := h2.resolve_right fun e => (S.second cj).ne (h.trans e.symm)
    have back : S.next c j = S.next c (S.next i c) := step.trans (S.face ci.symm).symm
    exact (S.distinct large ci (h.symm.trans (S.next_inj cj (S.second ci.symm) back))).elim
  have image : (nbr T c).image (S.oppositeRim c) = nbr T z := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      exact mem_nbr.mpr (across _ (mem_nbr.mp hi))
    rw [card_image_of_injOn inj, left, right]
  refine ⟨fun i hi => mem_nbr.mpr (across i (mem_nbr.mp hi)), inj, ?_⟩
  intro w hw
  exact mem_image.mp (show w ∈ (nbr T c).image (S.oppositeRim c) by rw [image]; exact hw)

end WheelLayers

/-- The drawing of a wheel, its surrounding cycle and the exterior
vertex z, with both cycles and the correspondence of their vertices. -/
structure SurroundedWheel (S : Sphere T) (c z : V) (n : ℕ) : Prop where
  size : Fintype.card V = 2 * n + 2
  layers : WheelLayers T c z
  cover : ∀ i, i ≠ c → i ≠ z → T.Adj c i ∨ T.Adj z i
  rim : Puncture.Clean S c
  outside : Puncture.Clean S z
  correspondence : Set.BijOn (S.oppositeRim c) (nbr T c) (nbr T z)
  degrees : ∀ i, (nbr T i).card = if i = c ∨ i = z then n else 5

theorem WheelStrip.surrounded {n : ℕ} (hn : 5 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a b u v c z : V)
      (P : WheelStrip G a b u v c z), SurroundedWheel P.S c z n := by
  obtain ⟨V, _, G, a, b, u, v, c, z, ⟨P⟩, L, size, degree⟩ := WheelStrip.layers hn
  have ne : c ≠ z := by
    have := P.distinct
    simp at this
    tauto
  have left : (nbr G c).card = n := by rw [degree, if_pos (.inl rfl)]
  have right : (nbr G z).card = n := by rw [degree, if_pos (.inr rfl)]
  have inside (i) (hi : G.Adj c i) : (nbr G i).card = 5 := by
    have miss : i ≠ z := fun e => L.apart (e ▸ hi)
    rw [degree, if_neg (not_or.mpr ⟨hi.ne.symm, miss⟩)]
  have outside (i) (hi : G.Adj z i) : (nbr G i).card = 5 := by
    have miss : i ≠ c := fun e => L.apart (e ▸ hi.symm)
    rw [degree, if_neg (not_or.mpr ⟨miss, hi.ne.symm⟩)]
  have rim := L.rim P.S (by omega) inside
  refine ⟨V, inferInstance, G, a, b, u, v, c, z, P, size, L, L.cover ne size left right, rim,
    L.swap.rim P.S (by omega) outside, ?_, degree⟩
  exact L.edge_bijection P.S hn ne size left right outside rim

end SimpleGraph.Contacts
