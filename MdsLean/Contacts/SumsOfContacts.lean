/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Quantities
import MdsLean.Contacts.SplitLink
import MdsLean.Contacts.Components
import MdsLean.Contacts.RepeatExact
import MdsLean.Contacts.ContactDegrees
import MdsLean.Contacts.BipartitePlanar
import MdsLean.Contacts.Retained
import MdsLean.Contacts.MoveParts

/-!
# Section 2. Sums of contacts

We prove the three bounds and then give examples attaining the minimum,
using singleton parts or a path inserted into one face.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- Planar graphs are closed under taking minors. -/
theorem planar_minorClosed : MinorClosed (fun _ _ G => G.IsPlanar) :=
  fun _ _ _ _ _ _ hG hm => ⟨hG.1.minor hm, hG.2.minor hm⟩

section Bounds

variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

/-- Lemma 2.1. In a triangulation, the ends of an edge have two common neighbors. Therefore, each
of the n - q edges of the spanning trees reduces the sum by at least four. -/
theorem planar_total (hG : G.IsPlanar) (P : Parts G f) (hn : 4 ≤ Fintype.card V) :
    (∑ x, k G f x) + 12 ≤ 2 * Fintype.card V + 4 * Fintype.card C := by
  obtain ⟨T, hT, ⟨S⟩⟩ := plane_iff_isPlanar.mpr hG (by omega)
  have Q : Parts T f := ⟨P.onto, fun c => (P.conn c).mono fun _ _ he => hT he⟩
  have before : (∑ x, k G f x) ≤ ∑ x, k T f x := sum_le_sum fun x _ => k_mono hT f x
  have size := S.size
  have count := forest_contacts Q (S.completion hT hn).sides
  omega

/-- The induction for Lemma 2.2. The number of vertices decreases as long as a vertex outside
the image of ι is not alone in its part or has at most one contact. -/
theorem reduce_outside {I : Type}
    {F D : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} (minor : MinorClosed F)
    (complete : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), F V G → 3 ≤ Fintype.card V →
      ∃ T, G ≤ T ∧ F V T ∧ D V T ∧ ∀ y, ∃ u, T.Adj y u ∧ OpenLink T y u)
    (hq : 3 ≤ Fintype.card C) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → C) (ι : I → V),
      Fintype.card V = n → Function.Injective ι → F V G → Parts G f →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (g : W → C) (j : I → W),
        Function.Injective j ∧ D W H ∧ Parts H g ∧
        (∀ i, k G f (ι i) ≤ k H g (j i)) ∧
        ∀ y, y ∉ Set.range j → (∀ z, g z = g y → z = y) ∧ 2 ≤ k H g y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro V _ G f ι hV hι hG P
  have hn : 3 ≤ Fintype.card V := hq.trans (Fintype.card_le_of_surjective f P.onto)
  obtain ⟨T, hT, hFT, draw, link⟩ := complete V G hG hn
  have Q : Parts T f := ⟨P.onto, fun c => (P.conn c).mono fun _ _ he => hT he⟩
  by_cases hall : ∀ y, y ∉ Set.range ι → (∀ z, f z = f y → z = y) ∧ 2 ≤ k T f y
  · exact ⟨V, inferInstance, T, f, ι, hι, draw, Q, fun i => k_mono hT f _, hall⟩
  push Not at hall
  obtain ⟨y, hy, hbad⟩ := hall
  -- After removing y we add edges again and repeat with one fewer vertex.
  have smaller (H : SimpleGraph (Others y)) (g : Others y → C) (hm : H.IsMinor T)
      (R : Parts H g) (hle : ∀ x : Others y, k T f x.val ≤ k H g x) :
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (g : W → C) (j : I → W),
        Function.Injective j ∧ D W H ∧ Parts H g ∧
        (∀ i, k G f (ι i) ≤ k H g (j i)) ∧
        ∀ y, y ∉ Set.range j → (∀ z, g z = g y → z = y) ∧ 2 ≤ k H g y := by
    have hi (i : I) : ι i ≠ y := fun e => hy ⟨i, e⟩
    have hc := card_rest y
    obtain ⟨W, w, H', g', j, h1, h2, h3, h4, h5⟩ := ih (n - 1) (by omega) (Others y) H g
      (fun i => ⟨ι i, hi i⟩) (by omega) (fun a b e => hι (congrArg Subtype.val e))
      (minor _ _ _ _ hFT hm) R
    exact ⟨W, w, H', g', j, h1, h2, h3, fun i => (k_mono hT f _).trans
      ((hle ⟨ι i, hi i⟩).trans (h4 i)), h5⟩
  by_cases halone : ∀ z, f z = f y → z = y
  swap
  · -- Case 1. Contract yu within its part.
    push Not at halone
    obtain ⟨u, he, same⟩ := Q.mate halone
    obtain ⟨H, hm, R, keep⟩ := merge_step Q he same
    exact smaller H _ hm R keep
  -- Case 2. The part is {y}, and all neighbors are in the same other part.
  obtain ⟨u, hu, path⟩ := link y
  have hk := hbad halone
  have hB (z) (hz : T.Adj y z) : f z = f u := by
    have mem (a) (ha : T.Adj y a) : f a ∈ foreign T f y :=
      mem_foreign.mpr ⟨fun e => ha.ne (halone a e).symm, a, ha, rfl⟩
    exact card_le_one.mp (show (foreign T f y).card ≤ 1 by unfold k at hk; omega)
      _ (mem z hz) _ (mem u hu)
  obtain ⟨g, R, keep⟩ := split_after_contraction Q halone hu hB path
  exact smaller _ g (Wagner.quotient_minor (into_parts hu)) R keep

/-- Lemma 2.2. The graph H is a triangulation of the sphere, and the map j is the inclusion of
X into its vertex set. -/
theorem to_triangulation (hG : G.IsPlanar) (P : Parts G f) (hq : 3 ≤ Fintype.card C) (X : Finset V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (g : W → C) (j : X → W),
      Function.Injective j ∧ Nonempty (Sphere H) ∧ Parts H g ∧
      (∀ x : X, k G f x ≤ k H g (j x)) ∧
      ∀ y, y ∉ Set.range j → (∀ z, g z = g y → z = y) ∧ 2 ≤ k H g y :=
  reduce_outside (D := fun _ _ H => Nonempty (Sphere H)) planar_minorClosed (by
    intro W _ H hH hn
    obtain ⟨T, hT, ⟨S⟩⟩ := plane_iff_isPlanar.mpr hH hn
    refine ⟨T, hT, S.plane.isPlanar, ⟨S⟩, fun y => ?_⟩
    letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu⟩ := S.connected.exists_adj_of_nontrivial y
    exact ⟨u, hu, S.openLink hu⟩) hq _ V G f Subtype.val rfl Subtype.val_injective hG P

omit [Fintype C] in
/-- If the vertices outside X are parts on their own, then the contacts of a vertex are its
contacts with the parts in X and its edges to the vertices outside X. -/
theorem contacts_split {X : Finset V} (hY : Separate f X) (x : V) :
    k G f x = kept G f X x + (withinSet G Xᶜ x).card := by
  have e : foreign G f x = (other G f X x).image f ∪ (withinSet G Xᶜ x).image f := by
    ext c
    rw [mem_foreign, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨hn, y, he, rfl⟩
      by_cases h : y ∈ X
      · exact .inl ⟨y, mem_other.mpr ⟨⟨h, he⟩, hn⟩, rfl⟩
      · exact .inr ⟨y, mem_within.mpr ⟨mem_compl.mpr h, he⟩, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · obtain ⟨⟨_, he⟩, hn⟩ := mem_other.mp hy
        exact ⟨hn, y, he, rfl⟩
      · obtain ⟨hc, he⟩ := mem_within.mp hy
        exact ⟨fun h => he.ne (hY y (mem_compl.mp hc) x h).symm, y, he, rfl⟩
  have d : Disjoint ((other G f X x).image f) ((withinSet G Xᶜ x).image f) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    obtain ⟨z, hz, he⟩ := mem_image.mp h2
    have h3 := mem_compl.mp (mem_within.mp hz).1
    exact h3 (hY z h3 y he ▸ (mem_other.mp hy).1.1)
  have i : Set.InjOn f (withinSet G Xᶜ x) := fun y hy z _ he =>
    hY y (mem_compl.mp (mem_within.mp hy).1) z he
  unfold k kept
  rw [e, card_union_of_disjoint d, card_image_of_injOn i]

omit [Fintype V] [Fintype C] in
theorem kept_sum (G : SimpleGraph V) (f : V → C) (X : Finset V) :
    (∑ x, k (G.induce (X : Set V)) (labels f X) x) = ∑ x ∈ X, kept G f X x := by
  simp_rw [kept_restrict]
  exact sum_finset_coe (fun x => kept G f X x) X

omit [Fintype C] in
/-- In Lemma 2.4 we separate the contacts in H[X] and those with the singleton parts in Y. -/
theorem contacts_in_set {X : Finset V} (hY : ∀ y ∉ X, ∀ z, f y = f z → y = z) :
    (∑ x ∈ X, k G f x) =
      (∑ x, k (G.induce (X : Set V)) (labels f X) x) + arcs G X Xᶜ := by
  rw [kept_sum, arcs, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => contacts_split hY x

omit [Fintype V] [Fintype C] in
theorem arcs_twice (H : SimpleGraph V) (Y : Finset V) :
    arcs H Y Y = 2 * (H.induce (Y : Set V)).edgeFinset.card := by
  rw [← arcs_induce, ← sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun x _ => card_nbr _ x

omit [Fintype C] in
/-- Each edge of H[X] contributes two and each edge between X and Y
contributes one to the degree sum on X. -/
theorem degrees_on_set (G : SimpleGraph V) (X : Finset V) :
    (∑ x ∈ X, (nbr G x).card) =
      2 * (G.induce (X : Set V)).edgeFinset.card + (edgesBetween G X Xᶜ).card := by
  rw [← arcs_twice, edgesBetween_card _ _ _ disjoint_compl_right, sum_deg_on]

omit [Fintype C] in
/-- Each cut edge is exactly one contact with a singleton part in Y. -/
theorem contacts_and_cut {X : Finset V} (hY : Separate f X) :
    (∑ x ∈ X, k G f x) = (∑ x, k (G.induce (X : Set V)) (labels f X) x) +
      (edgesBetween G X Xᶜ).card := by
  rw [edgesBetween_card _ _ _ disjoint_compl_right]
  exact contacts_in_set hY

/-- Subtract |E(X,Y)|. What remains is the total in H[X], to which
we apply Lemma 2.1. -/
theorem subtract_cut (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 4 ≤ X.card) :
    (∑ x ∈ X, k G f x) + 12 ≤
      2 * X.card + 4 * (Fintype.card C - Xᶜ.card) + (edgesBetween G X Xᶜ).card := by
  obtain ⟨partsX, countX⟩ := hY.partition P
  have orderX : Fintype.card ((X : Set V) : Type) = X.card := Fintype.card_coe X
  have inside := planar_total (V := ((X : Set V) : Type)) (C := X.image f)
    (planar_minorClosed _ _ _ _ S.plane.isPlanar (IsMinor.of_induce G _))
    partsX (by rwa [orderX])
  rw [orderX, Fintype.card_coe, countX] at inside
  rw [contacts_and_cut hY]
  omega

/-- The degrees on X, plus |E(X,Y)|, count every edge twice except
the edges within Y. This identity does not require planarity. -/
theorem degrees_and_cut (G : SimpleGraph V) (X : Finset V) :
    (∑ x ∈ X, (nbr G x).card) + (edgesBetween G X Xᶜ).card +
      2 * (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card = 2 * G.edgeFinset.card := by
  rw [edgesBetween_card _ _ _ disjoint_compl_right, ← arcs_twice, ← degree_edge_count,
    sum_degrees_cut G X]
  have := sum_deg_on G X X
  omega

/-- The size identity of the sphere, written as an edge count. -/
theorem Sphere.edge_total {V : Type} [Fintype V] {T : SimpleGraph V} (S : Sphere T) :
    T.edgeFinset.card + 6 = 3 * Fintype.card V := by
  have e := S.size
  rw [degree_edge_count] at e
  omega

/-- Add |E(X,Y)|. Count every edge except those in H[Y] twice. The
triangulation has 3|V(H)| − 6 edges. Fact 2.3 subtracts the two incidences
of each of at least |V(H)| − q internal edges. -/
theorem add_cut (S : Sphere G) (P : Parts G f) {X : Finset V} (hY : Separate f X) :
    (∑ x ∈ X, k G f x) + (edgesBetween G X Xᶜ).card + 12 +
      2 * (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card ≤
        4 * Fintype.card V + 2 * Fintype.card C := by
  have counted := degrees_and_cut G X
  have edges := S.edge_total
  have degrees := (contact_degrees P hY).1
  have before : (∑ x ∈ X, k G f x) + (edgesBetween G X Xᶜ).card + 12 +
      2 * (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card +
      2 * (Fintype.card V - Fintype.card C) ≤ 6 * Fintype.card V := by omega
  omega

/-- Add the two bounds of Lemma 2.4 using n = m + |Y|.
When the final inequality is tight, both summands must be tight. -/
theorem combine_cut_bounds {m n q y k e t : ℕ} (order : m + y = n) (hy : y ≤ q)
    (minus : k + 12 ≤ 2 * m + 4 * (q - y) + t)
    (plus : k + t + 12 + 2 * e ≤ 4 * n + 2 * q) :
    k + e + 12 ≤ 3 * m + 3 * q ∧ (k + 12 = 3 * m + 3 * q →
      e = 0 ∧ k + 12 = 2 * m + 4 * (q - y) + t ∧
        k + t + 12 + 2 * e = 4 * n + 2 * q) := by
  have sum := Nat.add_le_add minus plus
  have twice : 2 * k + 24 + 2 * e ≤ 6 * m + 6 * q := by omega
  have result : k + e + 12 ≤ 3 * m + 3 * q := by omega
  refine ⟨result, fun eq => ?_⟩
  have zero : e = 0 := by omega
  exact ⟨zero, by omega, by omega⟩

/-- Lemma 2.4, including the three consequences of equality used in Lemma 3.3. -/
theorem edge_count_sharp (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 4 ≤ X.card) :
    (∑ x ∈ X, k G f x) + (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card + 12 ≤
      3 * X.card + 3 * Fintype.card C ∧
    ((∑ x ∈ X, k G f x) + 12 = 3 * X.card + 3 * Fintype.card C →
      (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card = 0 ∧
      (∑ x, k (G.induce (X : Set V)) (labels f X) x) + 12 =
        2 * X.card + 4 * (Fintype.card C - Xᶜ.card) ∧
      (∑ x ∈ X, k G f x) + 2 * (Fintype.card V - Fintype.card C) = ∑ x ∈ X, (nbr G x).card) := by
  have minus := subtract_cut S P hY ha
  have plus := add_cut S P hY
  have order := card_add_card_compl X
  have hy : Xᶜ.card ≤ Fintype.card C := by have := hY.card_eq P; omega
  obtain ⟨bound, equality⟩ := combine_cut_bounds order hy minus plus
  refine ⟨bound, fun e => ?_⟩
  obtain ⟨zero, first, second⟩ := equality e
  -- In the first bound only the contacts in H[X] remain after subtracting the cut.
  rw [contacts_and_cut hY] at first
  -- The second bound uses the degree identity and Fact 2.3.
  have degrees := degrees_and_cut G X
  have edges := S.edge_total
  refine ⟨zero, by omega, ?_⟩
  have parts_le := Fintype.card_le_of_surjective f P.onto
  clear minus plus order hy bound e equality first
  omega

theorem edge_count (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 4 ≤ X.card) :
    (∑ x ∈ X, k G f x) + (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card + 12 ≤
      3 * X.card + 3 * Fintype.card C :=
  (edge_count_sharp S P hY ha).1

omit [Fintype V] in
/-- The subgraph H[X] inherits planarity and has m vertices. -/
theorem planar_induced_edges (hG : G.IsPlanar) {X : Finset V} (ha : 3 ≤ X.card) :
    (G.induce (X : Set V)).edgeFinset.card + 6 ≤ 3 * X.card := by
  have orderX : Fintype.card ↥(X : Set V) = X.card := Fintype.card_coe X
  have bound := @planar_edges ↥(X : Set V) _ (FinsetCoe.fintype X)
    (hG.induce (X : Set V)) (by rwa [orderX])
  rw [orderX] at bound
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) 6) bound
  intro e he
  exact mem_edgeFinset.mpr (mem_edgeFinset.mp he)

/-- The third bound uses Fact 2.3, the planar bound on H[X] and the bipartite
planar bound on the cut. This argument also applies when m = 3. -/
theorem triangulation_third (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 3 ≤ X.card) :
    (∑ x ∈ X, k G f x) + 16 ≤ 6 * X.card + 2 * Fintype.card C := by
  have degrees := (contact_degrees P hY).1
  have Xedges := planar_induced_edges S.plane.isPlanar ha
  have cut := planar_cut_edges S.plane.isPlanar X (ha.trans (card_le_univ X))
  have := degrees_on_set G X
  omega

/-- The upper bounds of Theorem 1.2 for one graph and one set. -/
theorem sums_upper (hG : G.IsPlanar) (P : Parts G f) (X : Finset V) (ha : 3 ≤ X.card)
    (hq : 3 ≤ Fintype.card C) : (∑ x ∈ X, k G f x) ≤
      min (2 * X.card + 4 * Fintype.card C - 12)
        (min (3 * X.card + 3 * Fintype.card C - 12) (6 * X.card + 2 * Fintype.card C - 16)) := by
  obtain ⟨W, _, H, g, j, hj, ⟨S⟩, Q, hk, hb⟩ := to_triangulation hG P hq X
  let X' : Finset W := univ.image j
  have data : Retained G f X H g X' := retained hj hk hb
  have hX := data.size
  have hY := data.separate
  have hsum := data.total
  -- The first two bounds, first for m = 3 and then for m ≥ 4.
  have first_two : (∑ x ∈ X', k H g x) + 12 ≤ 2 * X'.card + 4 * Fintype.card C ∧
      (∑ x ∈ X', k H g x) + 12 ≤ 3 * X'.card + 3 * Fintype.card C := by
    by_cases h4 : X'.card = 3
    · have h1 : (∑ x ∈ X', k H g x) ≤ X'.card * (Fintype.card C - 1) := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x _ => by have := k_le_labels H g x; omega
      rw [h4] at h1
      constructor <;> omega
    have h1 := planar_total S.plane.isPlanar Q
      ((show 4 ≤ X'.card by omega).trans (card_le_univ X'))
    have h5 : X'ᶜ.card * 2 ≤ ∑ y ∈ X'ᶜ, k H g y := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun y hy => data.outside y (mem_compl.mp hy)
    have := sum_add_sum_compl X' fun x => k H g x
    have := card_add_card_compl X'
    have h2 := edge_count S Q hY (by omega)
    constructor <;> omega
  have third := triangulation_third S Q hY (by omega)
  omega

end Bounds

/-- The two classical bounds on the sum of m degrees. In the first,
count all edges of T once and the edges in T[X] once more. In the second,
count T[X] twice and the bipartite cut once. -/
theorem degree_pair_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPlanar) (X : Finset V) (ha : 3 ≤ X.card) :
    (∑ x ∈ X, (nbr G x).card) ≤
      min (3 * X.card + 3 * Fintype.card V - 12) (6 * X.card + 2 * Fintype.card V - 16) := by
  obtain ⟨T, sub, ⟨S⟩⟩ := plane_iff_isPlanar.mpr hG (ha.trans (card_le_univ X))
  have before : (∑ x ∈ X, (nbr G x).card) ≤ ∑ x ∈ X, (nbr T x).card :=
    sum_le_sum fun _ _ => card_le_card fun _ h => mem_nbr.mpr (sub (mem_nbr.mp h))
  have order : Fintype.card ↥(X : Set V) = X.card := Fintype.card_coe X
  have inside := (plane_iff_isPlanar.mpr (planar_minorClosed _ _ _ _ S.plane.isPlanar
    (IsMinor.of_induce T (X : Set V))) (by rwa [order])).size
  rw [arcs_induce, order] at inside
  have size := S.size
  rw [sum_degrees_cut T X] at size
  have cut := S.cut_bound X
  have count := sum_deg_on T X X
  omega

/-- Bowen's and West and Will's degree maximum for m ≤ q. Its proof
uses only planar edge counts and the degree construction. -/
theorem degreeSums_greatest {a q : ℕ} (ha : 3 ≤ a) (haq : a ≤ q) :
    IsGreatest (degreeSums a q) (min (3 * a + 3 * q - 12) (6 * a + 2 * q - 16)) := by
  have upper : ∀ s ∈ degreeSums a q, s ≤ min (3 * a + 3 * q - 12) (6 * a + 2 * q - 16) := by
    rintro s ⟨V, _, G, X, hG, rfl, rfl, rfl⟩
    exact degree_pair_bound hG X ha
  obtain ⟨V, _, G, S, X, hn, hx, _, _, lower⟩ := degree_run ha haq
  have witness : (∑ x ∈ X, (nbr G x).card) ∈ degreeSums a q :=
    ⟨V, inferInstance, G, X, S.plane.isPlanar, hn, hx, rfl⟩
  exact ⟨le_antisymm (upper _ witness) lower ▸ witness, upper⟩

/-- Theorem 1.2. -/
theorem sums_greatest {a q : ℕ} (ha : 3 ≤ a) (hq : 3 ≤ q) : IsGreatest (contactSums a q)
    (min (2 * a + 4 * q - 12) (min (3 * a + 3 * q - 12) (6 * a + 2 * q - 16))) := by
  have upper : ∀ s ∈ contactSums a q, s ≤
      min (2 * a + 4 * q - 12) (min (3 * a + 3 * q - 12) (6 * a + 2 * q - 16)) := by
    rintro s ⟨V, C, _, _, G, f, X, hG, P, rfl, rfl, rfl⟩
    exact sums_upper hG P X ha hq
  refine ⟨?_, upper⟩
  by_cases h : a ≤ q
  · -- Bowen's degree example with singleton parts.
    have degree := (degreeSums_greatest ha h).1
    rw [min_eq_right (by omega : min (3 * a + 3 * q - 12) (6 * a + 2 * q - 16) ≤
      2 * a + 4 * q - 12)]
    exact degreeSums_sub a q degree
  -- Add a path inside one face. Its new vertices have the label of the
  -- third corner, and every new vertex contributes two contacts.
  obtain ⟨W, D, _, _, U, B, g, hw, hd, P, _, _, hl⟩ := repeat_exact hq (le_of_not_ge h)
  have witness : (∑ x, k U g x) ∈ contactSums a q :=
    ⟨W, D, inferInstance, inferInstance, U, g, univ, B.S.plane.isPlanar,
      P, hd, card_univ.trans hw, rfl⟩
  -- The example attains the first expression. The upper bounds therefore
  -- imply that it is the minimum.
  have first : (∑ x, k U g x) = 2 * a + 4 * q - 12 := by omega
  exact le_antisymm (upper _ witness) ((min_le_left _ _).trans first.ge) ▸ witness

/-! ### The inequality after Theorem 1.2 -/

section Around

variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

/-- The set N(P) for the part P with label c. It contains the vertices outside P that have a
neighbor in P. -/
def around (G : SimpleGraph V) (f : V → C) (c : C) : Finset V :=
  univ.filter fun x => f x ≠ c ∧ ∃ y, f y = c ∧ G.Adj x y

/-- The numbers of contacts of all vertices and the sizes of the sets N(P) have the same sum. -/
theorem sum_around (G : SimpleGraph V) (f : V → C) :
    (∑ c, (around G f c).card) = ∑ x, k G f x := by
  have h := incidence (univ : Finset C) (univ : Finset V)
    (fun c x => f x ≠ c ∧ ∃ y, f y = c ∧ G.Adj x y)
  simp only [around]
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  unfold k
  congr 1
  ext c
  rw [mem_filter, mem_foreign]
  constructor
  · rintro ⟨_, hn, y, hy, he⟩
    exact ⟨hn.symm, y, he, hy⟩
  · rintro ⟨hn, y, he, hy⟩
    exact ⟨mem_univ _, hn.symm, y, hy, he⟩

theorem neighborhoods (hG : G.IsPlanar) (P : Parts G f) (hq : 3 ≤ Fintype.card C) :
    (∑ c, (around G f c).card) ≤ 2 * Fintype.card V + 4 * Fintype.card C - 12 := by
  have h := sums_upper hG P univ
    (by rw [card_univ]; exact hq.trans (Fintype.card_le_of_surjective f P.onto)) hq
  rw [card_univ] at h
  rw [sum_around]
  exact h.trans (min_le_left _ _)

/-! ### Dominating sets -/

/-- Fewer than q vertices have at least six contacts. -/
theorem few_six (hG : G.IsPlanar) (P : Parts G f) (hq : 0 < Fintype.card C) :
    (heavy G f 6).card < Fintype.card C := by
  by_cases h7 : Fintype.card C ≤ 6
  · rw [heavy_empty h7, card_empty]
    exact hq
  by_cases ha : (heavy G f 6).card < 3
  · omega
  have h1 := sums_upper hG P (heavy G f 6) (by omega) (by omega)
  have h2 := heavy_sum_le G f 6
  omega

/-- The map c assigns to every vertex outside the dominating set D a neighbor in D, and to every
vertex of D this vertex itself. This gives a connected partition into |D| parts, and fewer than
|D| vertices have at least six contacts. -/
theorem dominating {D : Finset V} (hG : G.IsPlanar) (hD : D.Nonempty) (c : V → V)
    (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v) (h2 : ∀ v ∉ D, G.Adj v (c v)) :
    Parts G (fun v => (⟨c v, hc v⟩ : D)) ∧
      (heavy G (fun v => (⟨c v, hc v⟩ : D)) 6).card < D.card := by
  have P : Parts G (fun v => (⟨c v, hc v⟩ : D)) := by
    refine parts_of_propagate (fun d => ⟨d.val, Subtype.ext (h1 _ d.property)⟩) ?_
    intro p a b hab ha step
    have e : c a = c b := congrArg Subtype.val hab
    have cc (v : V) : c (c v) = c v := h1 _ (hc v)
    have ha' : p (c a) := by
      by_cases h : a ∈ D
      · rwa [h1 a h]
      · exact step a (c a) (Subtype.ext (cc a).symm) (h2 a h) ha
    by_cases h : b ∈ D
    · rwa [e, h1 b h] at ha'
    · exact step (c b) b (Subtype.ext (cc b)) (h2 b h).symm (e ▸ ha')
  refine ⟨P, ?_⟩
  have h := few_six hG P (by rw [Fintype.card_coe]; exact card_pos.mpr hD)
  rwa [Fintype.card_coe] at h

end Around

end SimpleGraph.Contacts
