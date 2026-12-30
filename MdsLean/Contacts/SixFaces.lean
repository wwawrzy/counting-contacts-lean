/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SixEquality

/-!
# Lemma 3.5. Replace each deleted vertex by one diagonal

For each quadrilateral the labels form two consecutive pairs. Walking
with the face on a fixed side selects the two starting corners. The graph
on the surviving vertices uses these two corners for the new diagonal.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] {H : SimpleGraph V} {f : V → C}
  {X : Finset V} {x y : V}

namespace SixEquality

variable (E : SixEquality H f X)
include E

/-- At a corner with two boundary neighbors in the same part, their part
must be the corner's own part, by Lemma 3.3(a). -/
theorem same_part (hx : x ∈ X) {a b : V} (ha : H.Adj x a) (hb : H.Adj x b)
    (ne : a ≠ b) (eq : f a = f b) : f a = f x := by
  by_contra hn
  exact ne (E.unique hx ⟨ha, hn⟩ ⟨hb, fun e => hn (eq.trans e)⟩ eq)

/-- In an oriented four-sided face, two consecutive vertices are in the same
part and the other two are in the other part. -/
theorem consecutive (S : Sphere H) (sep : Separate f X) (big : 4 ≤ X.card)
    (hy : y ∈ quads H X) (he : H.Adj y x) :
    (x ∉ S.equalPairs f y ↔ S.next x y ∈ S.equalPairs f y) := by
  obtain ⟨hn, hd⟩ := mem_quads.mp hy
  have two : (foreign H f y).card = 2 := ((E.cases y hn).resolve_left (by omega)).2
  have order := big.trans (card_le_univ X)
  let a := S.next y x
  let b := S.next x y
  let w := S.opp y x
  have ha : H.Adj y a := S.first he
  have hb : H.Adj y b := S.second he.symm
  have hw : H.Adj y w := S.adj_opp he
  have ne : a ≠ b := S.distinct order he
  have label {u} (hu : H.Adj y u) : f u ∈ foreign H f y :=
    mem_foreign.mpr ⟨fun h => hu.ne (sep y hn u h.symm), u, hu, rfl⟩
  -- If the two neighbors at x had the same label, then x and the
  -- opposite corner w would both have that label as well.
  have different : f a ≠ f b := by
    intro eq
    have ax : f a = f x :=
      E.same_part (E.link hn he) (S.second he) (S.first he.symm) ne eq
    have wb : H.Adj w b := by
      have h := S.second hw
      rw [show S.next y w = b from S.four_step order he hd] at h
      exact h
    have aw : f a = f w :=
      E.same_part (E.link hn hw) (S.second ha).symm wb ne eq
    have sub : foreign H f y ⊆ {f a} := by
      intro c hc
      obtain ⟨_, u, hu, rfl⟩ := mem_foreign.mp hc
      have h := mem_nbr.mpr hu
      rw [S.four_list order he hd] at h
      change u ∈ ({w, x, a, b} : Finset V) at h
      simp only [mem_insert, mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      exacts [aw.symm, ax.symm, rfl, eq.symm]
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  have all : foreign H f y = {f a, f b} :=
    (eq_of_subset_of_card_le (insert_subset (label ha) (singleton_subset_iff.mpr (label hb)))
      (by rw [two, card_pair different])).symm
  have hx := label he
  rw [all, mem_insert, mem_singleton] at hx
  rw [Sphere.equalPairs, mem_filter, mem_filter, S.face he.symm]
  change ¬ (x ∈ nbr H y ∧ f x = f a) ↔ b ∈ nbr H y ∧ f b = f x
  simp only [mem_nbr, he, hb, true_and]
  rcases hx with e | e
  · rw [e]; simp [different.symm]
  rw [e]; simp [different.symm]

/-- Supply precisely the local hypotheses used by the diagonal construction. -/
def faces (S : Sphere H) (sep : Separate f X) (big : 4 ≤ X.card) : FourFaces H f X where
  S := S
  at_least_four := big.trans (card_le_univ X)
  link_in_X := E.link
  unique := fun {_} hx _ hu _ hv => E.unique hx
    ⟨(mem_other.mp hu).1.2, (mem_other.mp hu).2⟩ ⟨(mem_other.mp hv).1.2, (mem_other.mp hv).2⟩
  previous := E.consecutive S sep big

/-- Only the four degree-three vertices outside X remain. -/
theorem live_order : (live H X).card = X.card + 4 := by
  have rest : (Xᶜ.filter fun y => ¬ (nbr H y).card = 3) = quads H X := by
    ext y
    rw [mem_filter, mem_compl, mem_quads]
    exact ⟨fun h => ⟨h.1, ((E.cases y h.1).resolve_left h.2).1⟩,
      fun h => ⟨h.1, by omega⟩⟩
  have total := card_filter_add_card_filter_not (s := Xᶜ) fun y => (nbr H y).card = 3
  rw [rest, E.four] at total
  have := card_add_card_compl X
  have := card_add_card_compl (quads H X)
  unfold live
  omega

/-- By Lemma 3.3(a), losing at most the number of neighbors of x
in its own part suffices to leave x with degree at least six. -/
theorem degree (sep : Separate f X) (hx : x ∈ X) :
    (nbr H x).card = 6 + (own H f X x).card := by
  rw [← degree_split H sep hx, E.six x hx, add_comm]

end SixEquality

/-- Lemma 3.5. Apply Lemma 2.2 and then Lemma 3.3,
and replace all degree-four vertices outside the retained set by diagonals. -/
theorem six_neighbors {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}
    (hG : G.IsPlanar) (P : Parts G f) (hq : 8 ≤ Fintype.card C) (X : Finset V)
    (hX : X.card + 4 = Fintype.card C) (hk : ∀ x ∈ X, 6 ≤ k G f x) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (A : Finset W), H.IsPlanar ∧
      Fintype.card W = Fintype.card C ∧ A.card + 4 = Fintype.card C ∧
      ∀ x ∈ A, 6 ≤ (nbr H x).card := by
  obtain ⟨W, _, H, g, j, inj, ⟨S⟩, parts, transfer, outside⟩ :=
    to_triangulation hG P (by omega) X
  let Z := univ.image j
  have data : Retained G f X H g Z := retained inj transfer outside
  have card := data.size
  have high := data.threshold 6 hk
  have sep := data.separate
  have big : 4 ≤ Z.card := by omega
  -- The triangulation and the retained set satisfy all hypotheses of Lemma 3.3.
  have E := six_equality S parts hq (by omega) high sep data.outside
  -- Step 1. Delete the degree-four vertices in the complement and insert the diagonals.
  have survivors : (live H Z).card = Fintype.card C := by
    rw [E.live_order, card, hX]
  -- The consecutive pairs determine the new diagonal at each deleted vertex.
  let F := E.faces S sep big
  let A := univ.filter fun v : live H Z => v.val ∈ Z
  refine ⟨↥(live H Z), inferInstance, F.result, A, F.resultSphere.plane.isPlanar, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe, survivors]
  · rw [show A.card = Z.card from FourFaces.kept_count H Z, card, hX]
  -- Step 2. At most one uncompensated loss per neighbor in the same part.
  intro v hv
  have degree := E.degree sep (mem_filter.mp hv).2
  exact F.keeps_six v degree.symm.le

end SimpleGraph.Contacts
