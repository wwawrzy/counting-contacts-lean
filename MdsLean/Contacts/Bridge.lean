/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Consistency

/-!
# Auxiliary embedding argument. Cutting a cotree edge

A connected graph with exactly the tree edge count admits a cut separating
the ends of any specified edge, with no other edge across the cut. In the
dual of a sphere this will be used to justify diagonal flips.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {x y : V}

/-- Delete both orientations of one edge. -/
def without (T : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := T.Adj a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
  symm := fun _ _ h => ⟨h.1.symm, fun h' => h.2.2 h'.symm, fun h' => h.2.1 h'.symm⟩
  loopless := ⟨fun _ h => T.irrefl h.1⟩

/-- A minimal connected graph has no redundant edge. -/
theorem bridge (hc : T.Preconnected) (hs : (rows (nbr T)).card + 2 ≤ 2 * Fintype.card V)
    (he : T.Adj x y) :
    ∃ p : V → Prop, (¬ (p x ↔ p y)) ∧ ∀ u v, (without T x y).Adj u v → (p u ↔ p v) := by
  let U := without T x y
  have hn : ¬ U.Preconnected := by
    intro h
    have hh := connected_size h
    have sub : rows (nbr U) ⊂ rows (nbr T) := by
      constructor
      · rintro ⟨i, j⟩ hij
        exact mem_rows.mpr (mem_nbr.mpr (mem_nbr.mp (mem_rows.mp hij)).1)
      · intro h'
        have hu : (x,y) ∈ rows (nbr U) := h' (mem_rows.mpr (mem_nbr.mpr he))
        exact (mem_nbr.mp (mem_rows.mp hu)).2.1 ⟨rfl, rfl⟩
    have := card_lt_card sub
    omega
  unfold Preconnected at hn
  push Not at hn
  obtain ⟨a, b, hab⟩ := hn
  let p := fun w => U.Reachable a w
  have pass (i j) (h : U.Adj i j) : p i ↔ p j :=
    ⟨fun hi => hi.trans h.reachable, fun hj => hj.trans h.symm.reachable⟩
  refine ⟨p, ?_, pass⟩
  intro eq
  have move (i j) (h : T.Adj i j) : p i ↔ p j := by
    by_cases h1 : i = x ∧ j = y
    · exact h1.1.symm ▸ h1.2.symm ▸ eq
    by_cases h2 : i = y ∧ j = x
    · exact h2.1.symm ▸ h2.2.symm ▸ eq.symm
    exact pass i j ⟨h, h1, h2⟩
  have all (v) : p v := by
    have hr := (reachable_iff_reflTransGen a v).mp (hc a v)
    induction hr with
    | refl => exact Reachable.rfl
    | tail _ h ih => exact (move _ _ h).mp ih
  exact hab (all b)

namespace Sphere

variable (S : Sphere T) {R : Finset V}

theorem cotree_size (hn : 4 ≤ Fintype.card V) (F : Forest T (fun _ => ()) R)
    (hr : R.card = 1) :
    (rows (nbr (S.cotree F))).card + 2 ≤ 2 * Fintype.card ↥(regions T S.tri) := by
  have he := S.face_count_lower hn
  have hs := S.size
  have hh := regionGraph_count F S.tri (fun _ _ => rfl)
  rw [internal_const] at hh
  have hc := card_sdiff_add_card_eq_card (subset_univ R)
  rw [card_univ, hr] at hc
  rw [Fintype.card_coe]
  unfold cotree
  omega

/-- The two incident faces of xy have only x and y in common. -/
theorem shared_corner (hn : 4 ≤ Fintype.card V) (he : T.Adj x y) {z : V}
    (h : z ∈ S.tri x y) (h' : z ∈ S.tri y x) : z = x ∨ z = y := by
  simp only [tri, mem_insert, mem_singleton] at h h'
  by_cases hx : z = x
  · exact .inl hx
  by_cases hy : z = y
  · exact .inr hy
  exact (S.distinct hn he (((h.resolve_left hx).resolve_left hy).symm.trans
    ((h'.resolve_left hy).resolve_left hx))).elim

end Sphere

namespace Sphere

variable (S : Sphere T) {R : Finset V}

/-- Cut the edge of the dual tree opposite xy. Away from its endpoints a
change of side is possible only across a primal tree edge. -/
theorem cut_cotree (hn : 4 ≤ Fintype.card V) (F : Forest T (fun _ => ()) R)
    (hr : R.card = 1) (he : T.Adj x y) (hf : y ∉ F.near x) :
    ∃ p : V → V → Prop,
      (∀ i j, T.Adj i j → (p i j ↔ p j (S.next i j))) ∧
      (¬ (p x y ↔ p y x)) ∧ ∀ i j, i ≠ x → i ≠ y → T.Adj i j → j ∉ F.near i →
        (p i j ↔ p j i) := by
  have hc : (S.cotree F).Preconnected :=
    regionGraph_connected S F S.tri (fun h => S.tri_turn h)
  obtain ⟨q, hq, pass⟩ := bridge hc (S.cotree_size hn F hr) (S.across hn F he hf)
  let p := fun i j => ∃ h : T.Adj i j, q (S.faceAt h)
  have read {i j} (h : T.Adj i j) : p i j ↔ q (S.faceAt h) :=
    ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨h, hh⟩⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j h
    rw [read h, read (S.second h), show S.faceAt h = S.faceAt (S.second h) from
      Subtype.ext (S.tri_turn h)]
  · rwa [read he, read he.symm]
  · intro i j hix hiy hij hF
    rw [read hij, read hij.symm]
    have hi : i ∈ (S.faceAt hij).val := by change i ∈ S.tri i j; simp [tri]
    have hi' : i ∈ (S.faceAt hij.symm).val := by change i ∈ S.tri j i; simp [tri]
    refine pass _ _ ⟨S.across hn F hij hF, ?_, ?_⟩
    · rintro ⟨a, b⟩
      rw [a] at hi
      rw [b] at hi'
      exact (S.shared_corner hn he hi hi').elim hix hiy
    · rintro ⟨a, b⟩
      rw [a] at hi
      rw [b] at hi'
      exact (S.shared_corner hn he hi' hi).elim hix hiy

end Sphere

end SimpleGraph.Contacts
