/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts

/-!
# Theorem 1.3. The marks for r = 11

Index the faces at x by the consecutive pairs y, next x y in its link.
If the first vertex is in X, use the edge xy. Otherwise use the second
edge at x when it goes to X, and the opposite edge when both vertices
lie in Y. Thus we mark every edge from x to X and every opposite edge
in Y. Each such undirected edge covers at most two of the indexed faces.
-/

open scoped Sym2
open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] {T : SimpleGraph V} {f : V → C}

namespace Sphere

variable (S : Sphere T)

/-- One edge already marked by x on the face indexed by y. -/
def faceMark (X : Finset V) (x y : V) : Sym2 V :=
  if y ∈ X then s(x, y) else if S.next x y ∈ X then s(x, S.next x y) else s(y, S.next x y)

/-- First mark every edge from x to X. Then, for each incident face
whose other two vertices are in Y, mark its edge in Y. -/
def marks (X : Finset V) (x : V) : Finset (Sym2 V) :=
  (withinSet T X x).image (fun y => s(x, y)) ∪
    (S.corners Xᶜ x).image (fun y => s(y, S.next x y))

/-- Each face at x has an edge marked by x. -/
theorem covers_face (X : Finset V) {x y : V} (he : T.Adj x y) :
    S.faceMark X x y ∈ S.marks X x := by
  unfold marks faceMark
  split_ifs with ha hb
  · exact mem_union_left _ (mem_image_of_mem _ (mem_within.mpr ⟨ha, he⟩))
  · exact mem_union_left _ (mem_image_of_mem _ (mem_within.mpr ⟨hb, S.first he⟩))
  exact mem_union_right _ (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_nbr.mpr he, mem_compl.mpr ha, mem_compl.mpr hb⟩))

/-- If the marked edge is incident with x, its other end is the first
or the second vertex of the pair. For an opposite edge the first vertex
must be one of its two ends. -/
theorem mark_twice (X : Finset V) (x : V) (e : Sym2 V) :
    ((nbr T x).filter fun y => S.faceMark X x y = e).card ≤ 2 := by
  by_cases incident : ∃ z, e = s(x, z)
  · obtain ⟨z, rfl⟩ := incident
    refine le_trans (card_le_card ?_) (card_le_two (a := z) (b := S.next z x))
    intro y hy
    obtain ⟨hy, eq⟩ := mem_filter.mp hy
    have he := mem_nbr.mp hy
    unfold faceMark at eq
    split_ifs at eq
    · have h : y = z := (Sym2.eq_iff.mp eq).elim (fun h => h.2) (fun h => h.2.trans h.1)
      exact mem_insert.mpr (.inl h)
    · have h : S.next x y = z := (Sym2.eq_iff.mp eq).elim (fun h => h.2) (fun h => h.2.trans h.1)
      exact mem_insert.mpr (.inr (mem_singleton.mpr (by rw [← h, S.back he])))
    rcases Sym2.eq_iff.mp eq with h | h
    · exact (he.ne h.1.symm).elim
    exact ((S.first he).ne h.2.symm).elim
  induction e using Sym2.inductionOn with
  | _ u v =>
    refine le_trans (card_le_card ?_) (card_le_two (a := u) (b := v))
    intro y hy
    have eq := (mem_filter.mp hy).2
    unfold faceMark at eq
    split_ifs at eq
    · exact (incident ⟨_, eq.symm⟩).elim
    · exact (incident ⟨_, eq.symm⟩).elim
    rw [mem_insert, mem_singleton]
    exact (Sym2.eq_iff.mp eq).imp And.left And.left

/-- At least eleven faces at x need at least six different marked edges. -/
theorem six_marks (X : Finset V) (x : V) (degree : 11 ≤ (nbr T x).card) :
    6 ≤ (S.marks X x).card := by
  have maps (y) (hy : y ∈ nbr T x) : S.faceMark X x y ∈ S.marks X x :=
    S.covers_face X (mem_nbr.mp hy)
  have count := card_le_mul_card_image_of_maps_to maps 2 (fun e _ => S.mark_twice X x e)
  omega

/-- Edges of the induced subgraph, with the original vertex names. -/
def insideEdges (T : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  T.edgeFinset ∩ X.sym2

theorem mem_insideEdges {X : Finset V} {u v : V} :
    s(u, v) ∈ insideEdges T X ↔ T.Adj u v ∧ u ∈ X ∧ v ∈ X := by
  rw [insideEdges, mem_inter, mem_edgeFinset, mem_edgeSet, mk_mem_sym2_iff]

theorem insideEdges_card (T : SimpleGraph V) (X : Finset V) :
    (insideEdges T X).card = (T.induce (X : Set V)).edgeFinset.card := by
  let f : ↥(X : Set V) ↪ V := Function.Embedding.subtype _
  have eq : insideEdges T X = (T.induce (X : Set V)).edgeFinset.map f.sym2Map := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_insideEdges, mem_map]
      constructor
      · rintro ⟨he, hu, hv⟩
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr he, rfl⟩
      rintro ⟨a, ha, eq⟩
      induction a using Sym2.inductionOn with
      | _ x y =>
        change s(x.val, y.val) = s(u, v) at eq
        have h : T.Adj x.val y.val := mem_edgeFinset.mp ha
        rcases Sym2.eq_iff.mp eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact ⟨h, x.property, y.property⟩
        rw [← h1, ← h2]
        exact ⟨h.symm, y.property, x.property⟩
  rw [eq, card_map]

/-- Only the ends can mark an edge in H[X]. For an edge in H[Y]
there are at most two choices, the third vertices of its two faces. -/
theorem who_marks (X : Finset V) {x u v : V} (hx : x ∈ X)
    (marked : s(u, v) ∈ S.marks X x) :
    (s(u, v) ∈ insideEdges T X ∧ (x = u ∨ x = v)) ∨
    (s(u, v) ∈ insideEdges T Xᶜ ∧ (x = S.next u v ∨ x = S.next v u)) := by
  rcases mem_union.mp marked with h | h
  · obtain ⟨y, hy, eq⟩ := mem_image.mp h
    obtain ⟨mem, he⟩ := mem_within.mp hy
    left
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨mem_insideEdges.mpr ⟨he, hx, mem⟩, .inl rfl⟩
    exact ⟨mem_insideEdges.mpr ⟨he.symm, mem, hx⟩, .inr rfl⟩
  obtain ⟨y, hy, eq⟩ := mem_image.mp h
  obtain ⟨hy, h1, h2⟩ := mem_filter.mp hy
  have he := mem_nbr.mp hy
  right
  rcases Sym2.eq_iff.mp eq with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · rw [← e]
    exact ⟨mem_insideEdges.mpr ⟨S.second he, h1, h2⟩, .inl (S.face he).symm⟩
  rw [← e]
  exact ⟨mem_insideEdges.mpr ⟨(S.second he).symm, h2, h1⟩, .inr (S.face he).symm⟩

theorem mark_bound (X : Finset V) (e : Sym2 V) :
    (X.filter fun x => e ∈ S.marks X x).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    by_cases h : u ∈ X
    · refine le_trans (card_le_card ?_) (card_le_two (a := u) (b := v))
      intro x hx
      obtain ⟨hx, hm⟩ := mem_filter.mp hx
      rcases S.who_marks X hx hm with ⟨_, ends⟩ | ⟨mem, _⟩
      · exact mem_insert.mpr (ends.imp_right mem_singleton.mpr)
      exact (mem_compl.mp (mem_insideEdges.mp mem).2.1 h).elim
    refine le_trans (card_le_card ?_) (card_le_two (a := S.next u v) (b := S.next v u))
    intro x hx
    obtain ⟨hx, hm⟩ := mem_filter.mp hx
    rcases S.who_marks X hx hm with ⟨mem, _⟩ | ⟨_, thirds⟩
    · exact (h (mem_insideEdges.mp mem).2.1).elim
    exact mem_insert.mpr (thirds.imp_right mem_singleton.mpr)

include S in
/-- Count the same pairs (vertex, marked edge) first by vertices
and then by edges. The cut between X and Y receives no marks. -/
theorem count_marks (X : Finset V) (degree : ∀ x ∈ X, 11 ≤ (nbr T x).card) :
    6 * X.card ≤ 2 * (T.induce (X : Set V)).edgeFinset.card +
      2 * (T.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card := by
  let E := insideEdges T X ∪ insideEdges T Xᶜ
  have all_in (x) (hx : x ∈ X) :
      E.filter (fun e => e ∈ S.marks X x) = S.marks X x := by
    ext e
    rw [mem_filter]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact mem_union.mpr ((S.who_marks X hx he).imp And.left And.left)
  have lower := sum_le_sum (s := X) fun x hx => S.six_marks X x (degree x hx)
  have upper := sum_le_sum (s := E) fun e _ => S.mark_bound X e
  have count : (∑ x ∈ X, (S.marks X x).card) =
      ∑ e ∈ E, (X.filter fun x => e ∈ S.marks X x).card := by
    calc
      _ = ∑ x ∈ X, ∑ e ∈ E, if e ∈ S.marks X x then 1 else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_boole, Nat.cast_id, all_in x hx]
      _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
  rw [sum_const, smul_eq_mul, count] at lower
  rw [sum_const, smul_eq_mul] at upper
  have bound : E.card ≤ (insideEdges T X).card + (insideEdges T Xᶜ).card := card_union_le _ _
  rw [insideEdges_card, insideEdges_card] at bound
  omega

include S in
/-- The planar graph H[X] has at most 3m − 6 edges. The other marks
therefore require at least six edges of H[Y]. -/
theorem six_edges_marked (X : Finset V) (big : 4 ≤ X.card)
    (degree : ∀ x ∈ X, 11 ≤ (nbr T x).card) :
    6 ≤ (T.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card := by
  have marks := S.count_marks X degree
  have planar := planar_induced_edges S.plane.isPlanar (show 3 ≤ X.card by omega)
  omega

end Sphere

/-- Apply Lemmas 2.2 and 2.4 and retain the six edges in Y in the bound. -/
theorem eleven_contacts [Fintype C] (hG : T.IsPlanar) (P : Parts T f)
    (hq : 3 ≤ Fintype.card C) (X : Finset V) (big : 4 ≤ X.card)
    (high : ∀ x ∈ X, 11 ≤ k T f x) : 8 * X.card + 18 ≤ 3 * Fintype.card C := by
  obtain ⟨W, _, H, g, j, inj, ⟨S⟩, parts, transfer, outside⟩ := to_triangulation hG P hq X
  let Z := univ.image j
  have data : Retained T f X H g Z := retained inj transfer outside
  have card := data.size
  have sep := data.separate
  have tall := data.threshold 11 high
  have lower := sum_le_sum tall
  rw [sum_const, smul_eq_mul] at lower
  have upper := edge_count S parts sep (by omega)
  have marks := S.six_edges_marked Z (by omega) fun z hz => (tall z hz).trans (k_le_nbr H g z)
  omega

end SimpleGraph.Contacts
