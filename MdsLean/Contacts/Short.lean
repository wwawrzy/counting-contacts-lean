/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ApexExample
import MdsLean.Contacts.CaseFigure
import MdsLean.Contacts.CoefficientGrowth
import MdsLean.Contacts.ColoringLink
import MdsLean.Contacts.ContactNotation
import MdsLean.Contacts.ContractFigures
import MdsLean.Contacts.DiagonalFigure
import MdsLean.Contacts.DvorakNorin
import MdsLean.Contacts.ForbiddenFigure
import MdsLean.Contacts.GainFigure
import MdsLean.Contacts.EdgeFigure
import MdsLean.Contacts.Overview
import MdsLean.Contacts.PhaseEstimate
import MdsLean.Contacts.PlaneFacts
import MdsLean.Contacts.RealClasses
import MdsLean.Contacts.FirstExamples
import MdsLean.Contacts.LargeSums
import MdsLean.Contacts.LeastIndex
import MdsLean.Contacts.ManyContacts
import MdsLean.Contacts.MarkFigure
import MdsLean.Contacts.MinorFigure
import MdsLean.Contacts.SplitFigure
import MdsLean.Contacts.WheelFigures

/-!
# Counting Contacts in Connected Partitions of Graphs

The results follow the order and numbering of the manuscript.

A connected partition of G is a map `f : V → C` with `Parts G f`. It sends each vertex to its part.
The number k_x is `k G f x`. Its sum k_G(X) is `kSet G f X`, and `nbr G x` is the set of
neighbors of x.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts.Short

section OneGraph

variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

/-! ## Section 1. Introduction -/

/-- Definition 1.1. Labels give nonempty connected parts, and each
contact is counted once. The last equality defines k_G(X). -/
theorem definition_1_1 (G : SimpleGraph V) (f : V → C) (X : Finset V) :
    (Parts G f ↔ ∀ c, (G.induce {x | f x = c}).Connected) ∧
    (∀ x, k G f x = (univ.filter fun c => f x ≠ c ∧ ∃ y, G.Adj x y ∧ f y = c).card) ∧
    kSet G f X = ∑ x ∈ X, k G f x :=
  ⟨connected_parts G f, count_contacts G f, rfl⟩

/-- Figure 1a). A path on n vertices is one part, and two vertices adjacent to the whole path are
the other parts. All n vertices of the path have two contacts. -/
theorem figure_1a {n : ℕ} (hn : 1 ≤ n) : (fanGraph 1 n).IsPlanar ∧
    Parts (fanGraph 1 n) (fanPart 1 n) ∧ ∀ i, k (fanGraph 1 n) (fanPart 1 n) (.inr i) = 2 :=
  long_path hn

/-- Figure 1a). Each vertex off the path sees only the part containing the path. -/
theorem figure_1a_outer {n : ℕ} (hn : 1 ≤ n) (i : Fin 2) :
    k (fanGraph 1 n) (fanPart 1 n) (.inl i) = 1 :=
  one_on_each_side hn i

/-- Figure 1b). The same path with six vertices is divided into three parts, so there are five
parts. The two ends of the path have two contacts, and the other six vertices have three. -/
theorem figure_1b : (fanGraph 1 6).IsPlanar ∧ Parts (fanGraph 1 6) figurePart ∧
    ∀ x, k (fanGraph 1 6) figurePart x = if x = .inr 0 ∨ x = .inr 5 then 2 else 3 :=
  divided_path

/-- Figure 1b). Six vertices have three contacts, although there are only five parts. -/
theorem figure_1b_six :
    (univ.filter fun x => k (fanGraph 1 6) figurePart x = 3).card = 6 :=
  six_with_three

/-- The centers in Section 1. Let D be a nonempty dominating set. The map c sends every vertex
outside D to a neighbor in D and every vertex of D to itself. This is a connected partition into
|D| parts, and fewer than |D| vertices have at least six contacts. -/
theorem dominating_set {D : Finset V} (hG : G.IsPlanar) (hD : D.Nonempty) (c : V → V)
    (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v) (h2 : ∀ v ∉ D, G.Adj v (c v)) :
    Parts G (fun v => (⟨c v, hc v⟩ : D)) ∧
      (heavy G (fun v => (⟨c v, hc v⟩ : D)) 6).card < D.card :=
  dominating hG hD c hc h1 h2

/-- For at least three centers the first sum bound applies to every
set of noncenters. Fewer than q noncenters have six or more contacts. -/
theorem noncenter_contacts {D : Finset V} (hG : G.IsPlanar) (hq : 3 ≤ D.card)
    (c : V → V) (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v) (h2 : ∀ v ∉ D, G.Adj v (c v)) :
    let a := fun v => (⟨c v, hc v⟩ : D)
    (∀ X : Finset V, Disjoint X D → kSet G a X + 12 ≤ 2 * X.card + 4 * D.card) ∧
      (Dᶜ.filter fun x => 6 ≤ k G a x).card < D.card :=
  noncenters hG hq c hc h1 h2

/-- The estimate in the introduction. The threshold in the first
phase changes from three to six. The condition on Y and the estimate
for the last phase are the inputs from the cited algorithm. -/
theorem phase_estimate {D : Finset V} (hG : G.IsPlanar) (hn : D.Nonempty)
    (c : V → V) (hc : ∀ v, c v ∈ D) (h1 : ∀ v ∈ D, c v = v)
    (h2 : ∀ v ∉ D, G.Adj v (c v)) (Y : Finset V)
    (other : ∀ v ∈ Y, v ∉ D ∧ 6 ≤ k G (fun u => (⟨c u, hc u⟩ : D)) v)
    (ε last : ℝ) (cost : last ≤ (7 + ε) * D.card) :
    (∀ x, PhaseEstimate.firstChoice G 6 x → PhaseEstimate.firstChoice G 3 x) ∧
    (PhaseEstimate.counted G D Y).card < D.card ∧
    4 * (D.card : ℝ) + last ≤ (11 + ε) * D.card ∧
    ((PhaseEstimate.counted G D Y).card : ℝ) + last < (8 + ε) * D.card :=
  PhaseEstimate.factors hG hn c hc h1 h2 Y other ε last cost

/-- Theorem 1.2. -/
theorem theorem_1_2 {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) : IsGreatest (contactSums m q)
    (min (2 * m + 4 * q - 12) (min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16))) :=
  sums_greatest hm hq

/-- After Theorem 1.2. For m ≤ q, the minimum of the last two expressions is also the maximum for
degrees, so larger parts do not increase it. -/
theorem theorem_1_2_degrees {m q : ℕ} (hm : 3 ≤ m) (hmq : m ≤ q) :
    min (2 * m + 4 * q - 12) (min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16)) =
      min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16) ∧
    IsGreatest (degreeSums m q) (min (3 * m + 3 * q - 12) (6 * m + 2 * q - 16)) :=
  ⟨by omega, degreeSums_greatest hm hmq⟩

/-- After Theorem 1.2. At and beyond q vertices every extra vertex
increases the maximum by two. -/
theorem theorem_1_2_increment {m q : ℕ} (hm : q ≤ m) (hq : 3 ≤ q) :
    IsGreatest (contactSums m q) (2 * m + 4 * q - 12) ∧
    IsGreatest (contactSums (m + 1) q) ((2 * m + 4 * q - 12) + 2) :=
  two_more hm hq

/-- The average number of contacts is at most 2 + 4q/|V|. -/
theorem average_planar (hG : G.IsPlanar) (P : Parts G f) (hn : 0 < Fintype.card V) :
    ((∑ x, k G f x : ℕ) : ℝ) / Fintype.card V ≤
      2 + 4 * ((Fintype.card C : ℝ) / Fintype.card V) :=
  planar_average hG P hn

/-- After Theorem 1.2. The sum of the sizes of the sets N(P) is the sum of all numbers of contacts,
and it is at most 2|V(G)| + 4q - 12. -/
theorem neighborhoods (hG : G.IsPlanar) (P : Parts G f) (hq : 3 ≤ Fintype.card C) :
    (∑ c, (around G f c).card) = ∑ x, k G f x ∧
      (∑ c, (around G f c).card) ≤ 2 * Fintype.card V + 4 * Fintype.card C - 12 :=
  ⟨sum_around G f, Contacts.neighborhoods hG P hq⟩

/-- Theorem 1.3 with the values in (1). Every q ≥ max{88, 2r + 8} is large enough. -/
theorem theorem_1_3 {r q : ℕ} (hr : 3 ≤ r) (hq : max 88 (2 * r + 8) ≤ q) :
    IsGreatest (contactCounts r q)
      (if r ≤ 5 then (4 * q - 12) / (r - 2)
       else if r = 6 then 2 * (q / 2) - 4
       else if r ≤ 10 then (3 * q - 12) / (r - 3)
       else if r = 11 then (3 * q - 18) / 8
       else (2 * q - 16) / (r - 6)) := by
  -- The count for eleven contacts will use Lemma 2.4, which needs m ≥ 4.
  -- If m ≤ 3, it is strictly below the proposed value in every case.
  have large := four_le_proposed hr hq
  have reduce := enough_from_four (contactCounts r q) large
  -- Establish the common inequality before distinguishing cases.
  have inequality := all_allowed (r := r) (q := q) (by omega)
  -- For Cases 2 to 5 the singleton examples reduce the problem to an upper bound.
  have later := fun h6 : 6 ≤ r => many_contacts h6 hq
  -- Case 1. Subtract 2m and then apply Lemmas 3.2 and 3.1.
  by_cases h : r ≤ 5
  · rw [if_pos h] at reduce ⊢
    change IsGreatest (contactCounts r q) ((4 * q - 12) / (r - 2))
    exact (few_contacts hr h (by omega) reduce inequality).1
  -- Cases 2 to 5. Treat 6, 7 through 10, 11, and finally r ≥ 12.
  · rw [if_neg h] at reduce ⊢
    have hr6 : 6 ≤ r := by omega
    exact (later hr6 (many_upper hr6 hq reduce inequality)).1

/-- After Theorem 1.3. For r ≤ 5 and all q ≥ 72, parts that induce paths give the maximum. -/
theorem theorem_1_3_paths {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 72 ≤ q) :
    IsGreatest (contactCounts r q) ((4 * q - 12) / (r - 2)) ∧
      (4 * q - 12) / (r - 2) ∈ pathCounts r q :=
  few_contacts hr hr5 hq (enough_from_four _ (four_le_first hr hr5 hq)) (all_allowed (by omega))

/-- After Theorem 1.3. For r ≥ 6 and all q ≥ max{88, 2r + 8}, the maximum for contacts is equal to
the maximum for degrees. -/
theorem theorem_1_3_degrees {r q : ℕ} (hr : 6 ≤ r) (hq : max 88 (2 * r + 8) ≤ q) :
    IsGreatest (contactCounts r q) (values r q) ∧ IsGreatest (degreeCounts r q) (values r q) :=
  many_contacts hr hq
    (many_upper hr hq (enough_from_four _ (four_le_values hr hq)) (all_allowed (by omega)))

/-- After Theorem 1.3. For r ≤ 5, the maximum for degrees is q. -/
theorem theorem_1_3_degrees_small {r q : ℕ} (hr : r ≤ 5) (hq : 88 ≤ q) :
    IsGreatest (degreeCounts r q) q :=
  degrees_small hr hq

/-- For 3 ≤ r ≤ 5 the maximum with path parts strictly exceeds the
maximum for degrees. -/
theorem theorem_1_3_comparison {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 88 ≤ q) :
    IsGreatest (degreeCounts r q) q ∧
      IsGreatest (pathCounts r q) ((4 * q - 12) / (r - 2)) ∧ q < (4 * q - 12) / (r - 2) :=
  more_than_degrees hr hr5 hq

/-- Theorem 1.3 for r = 6 and every q. -/
theorem theorem_1_3_six (q : ℕ) :
    IsGreatest (contactCounts 6 q) (if q ≤ 6 then 0 else 2 * (q / 2) - 4) :=
  six_all q

/-- Theorem 1.4. The set `heavy G f (s + 1)` contains the vertices with more than s contacts, and
`fanGraph s n` consists of s + 1 independent vertices, a path on n vertices, and all edges between
them. -/
theorem theorem_1_4 {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} (hF : MinorClosed F)
    (s : ℕ) : List.TFAE [
    ∃ c : ℕ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      F V G → Parts G f → ∀ X : Finset V,
        kSet G f X ≤ s * X.card + c * Fintype.card C,
    ∃ c : ℕ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      F V G → Parts G f → (heavy G f (s + 1)).card ≤ c * Fintype.card C,
    ∃ n : ℕ, 1 ≤ n ∧ ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)) ∧
      ¬ F _ (fanGraph s n)] :=
  paper_closed_classes hF s

/-- Theorem 1.4 when c is allowed to be real. In a) → b) we keep
the given c, and in b) → c) we choose n > c(s + 2). -/
theorem theorem_1_4_real {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} (hF : MinorClosed F)
    (s : ℕ) : List.TFAE [
    ∃ c : ℝ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      F V G → Parts G f → ∀ X : Finset V,
        (kSet G f X : ℝ) ≤ s * (X.card : ℝ) + c * Fintype.card C,
    ∃ c : ℝ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      F V G → Parts G f → ((heavy G f (s + 1)).card : ℝ) ≤ c * Fintype.card C,
    ∃ n : ℕ, 1 ≤ n ∧ ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)) ∧
      ¬ F _ (fanGraph s n)] :=
  real_closed_classes hF s

/-- With t = s + 3 the average in a graph without a K_t minor is at
most t − 3 + cq/|V|. -/
theorem average_minor (s : ℕ) :
    ∃ c : ℕ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      G.IsKMinorFree (s + 3) → Parts G f → 0 < Fintype.card V →
        ((∑ x, k G f x : ℕ) : ℝ) / Fintype.card V ≤
          s + c * ((Fintype.card C : ℝ) / Fintype.card V) :=
  minor_average s

/-- The least admissible list size is at most t if and only if the
clustering property holds for all lists of size at least t. -/
theorem clustered_number (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (t : ℕ) :
    ListNumberAtMost F t ↔ ClusteredLists F t :=
  list_number_iff F t

/-- Theorem 1.5 (Dvořák and Norin). Both directions are proved
under the hypotheses of the theorem, including bounded treewidth. -/
theorem theorem_1_5 {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (width : BoundedWidth F) (t : ℕ) (ht : 1 ≤ t) :
    ListNumberAtMost F t ↔ ColoringExclusions F t :=
  (clustered_number F t).trans (Islands.dvorak_norin hF width t ht)

/-- The condition on excluded graphs in the cited Theorem 1.5, at
t = s + 2, is equivalent to both a) and b) of Theorem 1.4. -/
theorem after_theorem_1_5 {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (s : ℕ) :
    (LinearContacts F s ↔ ColoringExclusions F (s + 2)) ∧
    (FewVertices F s ↔ ColoringExclusions F (s + 2)) :=
  coloring_condition hF s

/-- For t = s + 2, apply Theorem 1.5 and identify its two excluded
graphs with those of Theorem 1.4c). The conclusions hold for both
natural and real constants in the contact bounds. -/
theorem coloring_consequence {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (width : BoundedWidth F) (s : ℕ) :
    (RealLinear F s ↔ ListNumberAtMost F (s + 2)) ∧
    (RealFew F s ↔ ListNumberAtMost F (s + 2)) ∧
    (LinearContacts F s ↔ ListNumberAtMost F (s + 2)) ∧
    (FewVertices F s ↔ ListNumberAtMost F (s + 2)) := by
  have criterion := theorem_1_5 hF width (s + 2) (by omega)
  obtain ⟨a, b⟩ := after_theorem_1_5 hF s
  have families : WithoutBoth F s ↔ ListNumberAtMost F (s + 2) := criterion.symm
  have real := real_closed_classes hF s
  exact ⟨(real.out 0 2).trans families, (real.out 1 2).trans families,
    a.trans criterion.symm, b.trans criterion.symm⟩

/-! ## Section 2. Sums of contacts -/

/-- The three standard facts on planar graphs used before Lemma 2.1.
The triangulation is on the same vertex set. Its faces are sets of
three directed sides, with the outer face included in the count. -/
theorem before_lemma_2_1 (hG : G.IsPlanar) (hn : 3 ≤ Fintype.card V) :
    (∃ T : SimpleGraph V, G ≤ T ∧ Nonempty (Sphere T)) ∧
    (∀ (T : SimpleGraph V) (S : Sphere T), T.edgeFinset.card + 6 = 3 * Fintype.card V ∧
      (regions T S.faceSides).card + 4 = 2 * Fintype.card V ∧
      ∀ F ∈ regions T S.faceSides, F.card = 3) ∧
    (G.IsBipartite → G.edgeFinset.card + 4 ≤ 2 * Fintype.card V) := by
  refine ⟨plane_iff_isPlanar.mpr hG hn, ?_, bipartite_edge_bound hG hn⟩
  intro T S
  refine ⟨S.edge_total, S.face_total, ?_⟩
  intro F hF
  obtain ⟨x, y, he, rfl⟩ := mem_regions.mp hF
  exact S.three_sides he

/-- Lemma 2.1. -/
theorem lemma_2_1 (hG : G.IsPlanar) (P : Parts G f) (hn : 4 ≤ Fintype.card V) :
    (∑ x, k G f x) + 12 ≤ 2 * Fintype.card V + 4 * Fintype.card C :=
  planar_total hG P hn

open Diagram.Edge in
/-- In the figure x and z are 0 and 1, and u₁ and u₂ are 2 and 3. -/
theorem figure_edge :
    panel.graph.IsPlanar ∧ Parts panel.graph trees.color ∧
    (∀ c, (trees.forest.restricted (Diagram.Trees.colorClass trees.color c)).IsTree) ∧
    (∀ i, i = 0 ∨ i = 1 → nbr panel.graph i = nbr panel.valid.graph i) ∧
    trees.forest.up 1 = 0 ∧ panel.graph.Adj 1 0 ∧
    panel.valid.sphere.next 0 1 = 2 ∧ panel.valid.sphere.next 1 0 = 3 ∧
    ∀ v, ((0 ∈ insert v (nbr panel.graph v) ∧ 1 ∈ insert v (nbr panel.graph v)) ↔
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) :=
  ⟨panel.planar, trees.parts, trees.spans, unchanged, incident⟩

/-- Lemma 2.2. The graph H is a triangulation of the sphere, and the map j is the inclusion of X
into its vertex set. -/
theorem lemma_2_2 (hG : G.IsPlanar) (P : Parts G f) (hq : 3 ≤ Fintype.card C) (X : Finset V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (g : W → C) (j : X → W),
      Function.Injective j ∧ Nonempty (Sphere H) ∧ Parts H g ∧
      (∀ x : X, k G f x ≤ k H g (j x)) ∧
      ∀ y, y ∉ Set.range j → (∀ z, g z = g y → z = y) ∧ 2 ≤ k H g y :=
  to_triangulation hG P hq X

open Diagram.CaseOne in
/-- The drawing of Case 1. Vertices 0 and 1 are y and u. -/
theorem figure_contract :
    panel.graph.IsPlanar ∧ Parts panel.graph trees.color ∧
    trees.color 0 = trees.color 1 ∧
    (∀ i j : Diagram.CaseOne.kept, result.Adj i j ↔ j.val ∈ right i.val) ∧
    (∀ i j : Diagram.CaseOne.kept, (result.Adj i j ∧ ¬panel.graph.Adj i.val j.val ↔
      (i.val = 1 ∧ (j.val = 3 ∨ j.val = 4)) ∨ (j.val = 1 ∧ (i.val = 3 ∨ i.val = 4)))) ∧
    Parts result (fun i : Diagram.CaseOne.kept => trees.color i.val) ∧
    ∀ i : Diagram.CaseOne.kept, k panel.graph trees.color i.val ≤
      k result (fun j : Diagram.CaseOne.kept => trees.color j.val) i :=
  ⟨panel.planar, trees.parts, rfl, contracted, new_edges, Diagram.CaseOne.contacts⟩

open Diagram.CaseTwo in
/-- In Case 2 the drawing shows the neighborhood of a singleton.
We check the split with u, v₅ and v₆ in one part. -/
theorem figure_divide :
    panel.graph.IsPlanar ∧ Parts panel.graph trees.color ∧
    (∀ z, trees.color z = trees.color 0 → z = 0) ∧
    (∀ z, panel.graph.Adj 0 z → trees.color z = trees.color 1) ∧
    OpenLink panel.graph 0 1 ∧
    (∀ i j : Diagram.CaseTwo.kept, result.Adj i j ↔ j.val ∈ right i.val) ∧
    (∀ i j : Diagram.CaseTwo.kept, (result.Adj i j ∧ ¬panel.graph.Adj i.val j.val ↔
      (i.val = 1 ∧ (j.val = 3 ∨ j.val = 4)) ∨ (j.val = 1 ∧ (i.val = 3 ∨ i.val = 4)))) ∧
    (∀ i : Diagram.CaseTwo.kept, (split.color i.val = 0 ↔ i.val = 1 ∨ i.val = 6 ∨ i.val = 7) ∧
      (split.color i.val = 1 ↔ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 8)) ∧
    Parts result (fun i : Diagram.CaseTwo.kept => split.color i.val) ∧
    ∀ i : Diagram.CaseTwo.kept, k panel.graph trees.color i.val ≤
      k result (fun j : Diagram.CaseTwo.kept => split.color j.val) i :=
  ⟨panel.planar, trees.parts, Diagram.CaseTwo.singleton, Diagram.CaseTwo.one_part,
    open_path, contracted,
    new_edges, colors, Diagram.CaseTwo.contacts⟩

/-- After Lemma 2.2. We identify the original set X with its image Z.
The remaining q − |Zᶜ| labels form connected parts in H[Z]. -/
theorem after_lemma_2_2 {W : Type} [Fintype W] {H : SimpleGraph W} {g : W → C}
    {X : Finset V} {j : X → W} (hj : Function.Injective j) (Q : Parts H g)
    (hk : ∀ x : X, k G f x ≤ k H g (j x))
    (hb : ∀ y, y ∉ Set.range j → (∀ z, g z = g y → z = y) ∧ 2 ≤ k H g y) :
    let Z := univ.image j
    kSet G f X ≤ kSet H g Z ∧ Retained G f X H g Z ∧
      Parts (H.induce (Z : Set W)) (labels g Z) ∧
      (Z.image g).card = Fintype.card C - Zᶜ.card := by
  have data := retained hj hk hb
  exact ⟨data.total, data, data.separate.partition Q⟩

/-- Fact 2.3. Every vertex outside X forms a singleton part. Equality forces
different labels on the neighbors outside each vertex's own part. -/
theorem fact_2_3 (P : Parts G f) {X : Finset V} (hY : Separate f X) :
    kSet G f X + 2 * (Fintype.card V - Fintype.card C) ≤ ∑ x ∈ X, (nbr G x).card ∧
    (kSet G f X + 2 * (Fintype.card V - Fintype.card C) = ∑ x ∈ X, (nbr G x).card →
      ∀ x ∈ X, Set.InjOn f {y | G.Adj x y ∧ f y ≠ f x}) :=
  contact_degrees P hY

omit [Fintype V] in
/-- Each edge between disjoint X and Y has a unique end in X.
Thus the count of these edges equals the count of incidences from X to Y. -/
theorem edges_between (G : SimpleGraph V) (X Y : Finset V) (hd : Disjoint X Y) :
    (∀ x y, s(x, y) ∈ edgesBetween G X Y ↔
      G.Adj x y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y))) ∧
    (edgesBetween G X Y).card = arcs G X Y :=
  ⟨fun _ _ => mem_edgesBetween G X Y, edgesBetween_card G X Y hd⟩

omit [Fintype C] in
/-- The graph H, its partition g, and the map j have the properties in Lemma 2.2, and Z is
the set X in H. Its total is the sum of the contacts in the induced
partition and the number of edges between X and Y. -/
theorem contacts_after_reduction {W : Type} [Fintype W] {H : SimpleGraph W} {g : W → C}
    {X : Finset V} {j : X → W}
    (hj : Function.Injective j) (ha : ∀ x : X, k G f x ≤ k H g (j x))
    (hb : ∀ y, y ∉ Set.range j → ∀ z, g z = g y → z = y) {Z : Finset W} (hZ : Z = univ.image j) :
    kSet H g Z = (∑ x, k (H.induce (Z : Set W)) (labels g Z) x) + (edgesBetween H Z Zᶜ).card ∧
    kSet G f X ≤ (∑ x, k (H.induce (Z : Set W)) (labels g Z) x) + (edgesBetween H Z Zᶜ).card := by
  subst hZ
  have h := contacts_and_cut (G := H) (f := g) (X := univ.image j) fun y hy z e =>
    (hb y (fun ⟨x, hx⟩ => hy (hx ▸ mem_image_of_mem j (mem_univ x))) z e.symm).symm
  refine ⟨h, ?_⟩
  unfold kSet
  rw [← h, ← sum_coe_sort X, sum_image fun _ _ _ _ e => hj e]
  exact sum_le_sum fun x _ => ha x

/-- The two inequalities added in the proof of Lemma 2.4. We move
the subtracted terms to the other side, avoiding truncated subtraction. -/
theorem lemma_2_4_bounds (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 4 ≤ X.card) :
    kSet G f X + 12 ≤ 2 * X.card + 4 * (Fintype.card C - Xᶜ.card) + (edgesBetween G X Xᶜ).card ∧
    kSet G f X + (edgesBetween G X Xᶜ).card + 12 +
      2 * (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card ≤
        4 * Fintype.card V + 2 * Fintype.card C :=
  ⟨subtract_cut S P hY ha, add_cut S P hY⟩

/-- Lemma 2.4, where G is the triangulation H of the manuscript. -/
theorem lemma_2_4 (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 4 ≤ X.card) :
    kSet G f X + (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card + 12 ≤
      3 * X.card + 3 * Fintype.card C ∧
    (kSet G f X + 12 = 3 * X.card + 3 * Fintype.card C →
      (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card = 0 ∧
      (∑ x, k (G.induce (X : Set V)) (labels f X) x) + 12 =
        2 * X.card + 4 * (Fintype.card C - Xᶜ.card) ∧
      kSet G f X + 2 * (Fintype.card V - Fintype.card C) = ∑ x ∈ X, (nbr G x).card) :=
  edge_count_sharp S P hY ha

/-- Equality in the bound without the edge term forces independence of Y,
equality in Lemma 2.1 on X, and equality in Fact 2.3. -/
theorem lemma_2_4_equality (S : Sphere G) (P : Parts G f) {X : Finset V}
    (hY : Separate f X) (ha : 4 ≤ X.card)
    (e : kSet G f X + 12 = 3 * X.card + 3 * Fintype.card C) :
    (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card = 0 ∧
      (∀ y ∈ Xᶜ, ∀ z ∈ Xᶜ, ¬ G.Adj y z) ∧
      (∑ x, k (G.induce (X : Set V)) (labels f X) x) + 12 =
        2 * X.card + 4 * (Fintype.card C - Xᶜ.card) ∧
      kSet G f X + 2 * (Fintype.card V - Fintype.card C) = ∑ x ∈ X, (nbr G x).card := by
  obtain ⟨zero, inside, fact⟩ := (lemma_2_4 S P hY ha).2 e
  exact ⟨zero, fun _ hy _ hz h => mem_compl.mp hz
    (link_of_no_edges zero (mem_compl.mp hy) h), inside, fact⟩

/-- Corollary 2.5. The sum of all numbers k_x ≥ r and the sum of all degrees at least r have the
same maximum. The formula is the larger of the two upper bounds in the proof. -/
theorem corollary_2_5 {r q : ℕ} (hr : 12 ≤ r) (hq : r < q) :
    IsGreatest (largeContactSums r q)
      (max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6)))) ∧
    IsGreatest (largeDegreeSums r q)
      (max (2 * q - 2) (2 * q - 16 + 6 * ((2 * q - 16) / (r - 6)))) :=
  large_sums hr hq

/-! ## Section 3. Vertices with many contacts -/

/-- Lemma 3.1. -/
theorem lemma_3_1 {T : SimpleGraph V} (S : Sphere T) {r : ℕ} (hr : 3 ≤ r) :
    ∃ (W C : Type) (_ : Fintype W) (_ : Fintype C) (G : SimpleGraph W) (f : W → C),
      G.IsPlanar ∧ Parts G f ∧ Paths G f ∧ Fintype.card C = Fintype.card V ∧
        ∑ v, ((nbr T v).card - 2) / (r - 2) ≤ (univ.filter fun x => r ≤ k G f x).card :=
  split_vertices S hr

open SplitFigure in
/-- The drawing in the proof of Lemma 3.1. Among the ten neighbors,
the vertices in positions 4 and 9 are unmarked. Position 5 is marked
even though the same part already occurs at position 4. -/
theorem figure_split :
    Parts valid.graph part ∧ Paths valid.graph part ∧ k valid.graph part 0 = 8 ∧
    MarkedLink valid.sphere part 0 turn pos 6 ∧ GapGroups 2 3 6 ∧
    pos 4 = 5 ∧ pos 7 = 8 ∧ part (turn 4) = part (turn 5) ∧ part (turn 9) = part (turn 8) ∧
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (g : W → Fin 10)
      (j : Fin 12 → W) (w : ℕ → W),
      Nonempty (Sphere G) ∧ Parts G g ∧ Paths G g ∧
      SegmentDrawing valid.sphere part 0 turn pos 2 3 6 G g j w ∧
      (∀ i < 3, ∀ a, 0 < a → a < 10 → (G.Adj (w i) (j (turn a)) ↔ listed i a)) ∧
      ∀ i < 3, foreign G g (w i) = SplitFigure.labels i ∧ k G g (w i) = 4 :=
  ⟨partition.1, partition.2, eight, chosen, groups, rfl, rfl, by decide +kernel,
    by decide +kernel, drawing⟩

/-- Lemma 3.2. Every q ≥ 72 is large enough. -/
theorem lemma_3_2 {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5) (hq : 72 ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), Nonempty (Sphere T) ∧ Fintype.card V = q ∧
      ∑ v, ((nbr T v).card - 2) / (r - 2) = (4 * q - 12) / (r - 2) :=
  triangulations hr hr5 hq

/-- The bounds on q obtained in the individual cases of the proof. -/
theorem lemma_3_2_by_case {r q : ℕ} (hr : 3 ≤ r) (hr5 : r ≤ 5)
    (hq : (if r = 3 then 3 else if r = 4 then 8 else 72) ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), Nonempty (Sphere T) ∧ Fintype.card V = q ∧
      ∑ v, ((nbr T v).card - 2) / (r - 2) = (4 * q - 12) / (r - 2) :=
  triangulations_by_case hr hr5 hq

/-- The two triangulations for r = 4, with eight and eleven vertices. -/
theorem figure_wheels :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V) (B : Bisect G x y),
      DoubleWheel B 6 ∧ Fintype.card V = 8 ∧
      (∀ i, (nbr G i).card = if i = B.a ∨ i = B.b then 6 else 4) ∧
      ∃ (M : Type) (_ : Fintype M) (U : SimpleGraph M) (f : V → M) (g : Fin 6 → M),
        Sewn B.tile.disk second_wheel.disk f g U ∧ GluedWheels B f g U 6 ∧
        Fintype.card M = 11 ∧
        (∀ i, (nbr U (f i)).card = if i = B.a then 8 else
          if i = B.b ∨ i = x ∨ i = y then 6 else 4) ∧
        ∀ u, u ∉ second_wheel.disk.rim → (nbr U (g u)).card = 4 :=
  WheelFigures.wheels

open WheelChain in
/-- One wheel with its outer cycle, before and after the addition of z. -/
theorem figure_outer :
    OneWheel Layers.valid12.sphere 0 11 5 ∧
      (∀ i : Fin 11, before Layers.valid12.graph 11 i.castSucc =
        if 6 ≤ i.val then 4 else 5) ∧
      (∀ i : Fin 11, Layers.valid12.graph.Adj 11 i.castSucc ↔ 6 ≤ i.val) ∧
      ∀ i, (nbr Layers.valid12.graph i).card = 5 :=
  WheelFigures.outer

open WheelChain in
open scoped RimVertices in
/-- The selected edges disappear. The two disks form one disk with
an outer cycle of length twelve. Here x and y are l 1 and r 1.
The last degree statements refer to the panel with z. -/
theorem figure_join :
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
      ∀ i, (nbr U (r i)).card = if i = 1 then 8 else 5 :=
  WheelFigures.joined

/-- Lemma 3.3. The lower bound of two contacts outside X is a hypothesis.
In (a) we count the neighbors outside the part of x and compare their
labels. In (b) the complement is independent. In (c) we count the four
vertices of degree three and describe all remaining vertices outside X. -/
theorem lemma_3_3 {H : SimpleGraph V} (S : Sphere H) (P : Parts H f)
    (hq : 8 ≤ Fintype.card C) (X : Finset V) (hX : X.card + 4 = Fintype.card C)
    (high : ∀ x ∈ X, 6 ≤ k H f x) (sep : Separate f X) (two : ∀ y ∉ X, 2 ≤ k H f y) :
    (∀ x ∈ X, (other H f univ x).card = 6 ∧
      Set.InjOn f {y | H.Adj x y ∧ f y ≠ f x}) ∧
    (∀ y ∉ X, ∀ z ∉ X, ¬ H.Adj y z) ∧
    (Xᶜ.filter fun y => (nbr H y).card = 3).card = 4 ∧
    ∀ y ∉ X, (nbr H y).card = 3 ∨ ((nbr H y).card = 4 ∧ k H f y = 2) := by
  have E := six_equality S P hq hX high sep two
  exact ⟨fun x hx => ⟨E.six x hx, E.unique hx⟩, fun _ hy _ hz h => hz (E.link hy h),
    E.four, E.cases⟩

open Diagram.Gain in
/-- The drawing in Lemma 3.3. We add vertex 5 as
a new part. Its four neighbors each gain one contact and vertex 4
retains its two contacts. The total increases by exactly six. -/
theorem figure_new_contacts :
    Nonempty (Sphere valid.graph) ∧ Parts valid.graph color ∧
    Separate color X ∧ Parts (valid.graph.induce (X : Set (Fin 6))) (labels color X) ∧
    (∀ i ∈ X, kept valid.graph color X i = 2) ∧
    (∑ i, k (valid.graph.induce (X : Set (Fin 6))) (labels color X) i) = 10 ∧
    ((nbr valid.graph 5).card = 4 ∧ k valid.graph color 5 = 2) ∧
    (∀ i ∈ X, k valid.graph color i = if i = 4 then 2 else 3) ∧
    (∑ i, k valid.graph color i) = 16 ∧
    (nbr valid.graph 5).card + k valid.graph color 5 = 6 :=
  ⟨⟨valid.sphere⟩, parts, separate, separate.induce parts, Diagram.Gain.before, before_sum,
    at_y, Diagram.Gain.after, total, sharp⟩

/-- Theorem 3.4 (Grünbaum and Motzkin), as stated before Lemma 3.5
for the triangulation dual to their graph. -/
theorem grunbaum_motzkin (S : Sphere G) (A : Finset V)
    (order : A.card + 4 = Fintype.card V)
    (six : ∀ x ∈ A, (nbr G x).card = 6) (three : ∀ x ∉ A, (nbr G x).card = 3) :
    Even (Fintype.card V) := by
  have rest : Aᶜ.card = 4 := Nat.add_left_cancel ((card_add_card_compl A).trans order.symm)
  exact grunbaum_motzkin_even (s := A.card) S ⟨A, rfl, rest, six, three⟩

/-- Before Lemma 3.5. For odd q ≥ 9 at most q − 5 vertices of a planar
graph of order q have degree at least six, a consequence of Theorem 2. -/
theorem before_lemma_3_5 (hG : G.IsPlanar) (large : 9 ≤ Fintype.card V)
    (odd : Odd (Fintype.card V)) :
    (univ.filter fun x => 6 ≤ (nbr G x).card).card ≤ Fintype.card V - 5 :=
  odd_six_degrees hG large odd

/-- Lemma 3.5. -/
theorem lemma_3_5 (hG : G.IsPlanar) (P : Parts G f) (hq : 8 ≤ Fintype.card C) (X : Finset V)
    (hX : X.card + 4 = Fintype.card C) (hk : ∀ x ∈ X, 6 ≤ k G f x) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (A : Finset W), H.IsPlanar ∧
      Fintype.card W = Fintype.card C ∧ A.card + 4 = Fintype.card C ∧
      ∀ x ∈ A, 6 ≤ (nbr H x).card :=
  six_neighbors hG P hq X hX hk

open Diagram.Diagonal in
/-- The drawing in Lemma 3.5. The right square has vertices 1,0,5,4 in order.
The other square has vertices 2,3,0,1. The labels of x and u are equal.
Only the deletion in the right square costs x a neighbor. -/
theorem figure_diagonal :
    Parts valid.graph color ∧
    (∀ y, y ∈ quads valid.graph X ↔ y = 6 ∨ y = 7) ∧
    (∀ i j, faces.diagonals.Adj i j ↔ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) ∧
    (∀ i j, ∀ (hi : i ∈ X) (hj : j ∈ X),
      faces.result.Adj ⟨i, mem_live hi⟩ ⟨j, mem_live hj⟩ ↔ j ∈ displayed i) ∧
    faces.result.IsPlanar ∧
    (faces.losses 0 = {7} ∧ faces.S.next 0 7 = 1 ∧ own valid.graph color X 0 = {1}) ∧
    (nbr faces.result ⟨0, mem_live ((in_X 0).mpr (by decide))⟩).card + 1 =
      (nbr valid.graph 0).card ∧ (nbr valid.graph 0).card = 6 :=
  ⟨trees.parts, centers, inserted, drawing, faces.resultSphere.plane.isPlanar,
    one_loss, Diagram.Diagonal.degree⟩

open scoped Sym2 in
open Diagram.Marking in
/-- Figure 11 in Case 4. The blue vertices X have at least eleven contacts
in the singleton partition. Vertex x marks five spokes and one rim edge.
Exactly x and u mark that rim edge from its two sides. -/
theorem figure_marks :
    valid.graph.IsPlanar ∧ Parts valid.graph id ∧ heavy valid.graph id 11 = X ∧
    (nbr valid.graph 0).card = 11 ∧
    valid.sphere.marks X 0 = markedEdges ∧ (valid.sphere.marks X 0).card = 6 ∧
    (X.filter fun v => s(10, 11) ∈ valid.sphere.marks X v) = {0, 12} :=
  ⟨valid.sphere.plane.isPlanar, singleton_parts _, blue, by rw [valid.degree]; rfl,
    exact_marks, Diagram.Marking.six, shared⟩

/-! ## Section 4. Classes closed under taking minors -/

open Diagram.Forbidden in
/-- Figure 12. For s = 1 and n = 5 the two excluded graphs are
K₃,₅ and the join of an independent pair with a path on five vertices.
We check all adjacencies, including the absence of edges in the upper row. -/
theorem figure_forbidden :
    (∀ i j : Fin 3 ⊕ Fin 5,
      (completeBipartiteGraph (Fin 3) (Fin 5)).Adj i j ↔ drawn false i j = true) ∧
    (completeBipartiteGraph (Fin 3) (Fin 5)).edgeFinset.card = 15 ∧
    (∀ i j : Fin 2 ⊕ Fin 5, (fanGraph 1 5).Adj i j ↔ drawn true i j = true) ∧
    (fanGraph 1 5).edgeFinset.card = 14 :=
  ⟨Diagram.Forbidden.first, fifteen, Diagram.Forbidden.second (k := 1), fourteen⟩

/-- Lemma 4.1 (Liu and Wood). Use degree sums to state the average
degree bound, including the empty minor. The constant precedes the
choice of the graph and of the vertex set A. -/
theorem lemma_4_1 (k t d : ℕ) (hk : 1 ≤ k) (_ht : 1 ≤ t) (_hd : 1 ≤ d) :
    ∃ c' : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), NoBiclique G k t →
      (∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.IsMinor G →
        (∑ w, (nbr H w).card) ≤ 2 * d * Fintype.card W) →
      ∀ A : Finset V, (Aᶜ.filter fun x => k ≤ (nbr G x ∩ A).card).card ≤ c' * A.card := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine ⟨2 * d + t * (2 * d) ^ s, fun V _ G free density A => ?_⟩
  apply liu_wood density free
  intro x hx
  exact ⟨mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

/-- Theorem 4.2 (Mader). One positive integer d works for every graph
excluding the complete minor of the given order. -/
theorem theorem_4_2 (t : ℕ) (_ht : 1 ≤ t) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsKMinorFree t →
      G.edgeFinset.card ≤ d * Fintype.card V := by
  refine ⟨maderConst t, ?_, fun _ _ _ free => mader_edges free⟩
  unfold maderConst
  exact Nat.one_le_of_lt (by positivity)

/-- Lemma 4.3. Count the vertices outside A with more than s neighbors in A.
The statement also holds for empty complement, with the preconnectedness convention. -/
theorem lemma_4_3 {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} (hF : MinorClosed F)
    {s n : ℕ} (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)))
    (h2 : ¬ F _ (fanGraph s n)) :
    ∃ c' : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A : Finset V), F V G →
      (G.induce ((Aᶜ : Finset V) : Set V)).Preconnected →
        (Aᶜ.filter fun x => s < (nbr G x ∩ A).card).card ≤ c' * A.card :=
  outside_vertices hF h1 h2

open Diagram.Cases in
/-- Figure 13. The four marked edges of panel a produce exactly panel b.
In the alternative panel c a marked center and the two orange vertices
are joined to four marked neighbors. -/
theorem figure_cases :
    (∀ i, (i ∉ chosen ∧ ∀ a ∈ chosen, before.Adj a i) ↔ i ∈ marked) ∧
    (before.induce {i | i ∉ chosen}).Connected ∧
    (∀ i j, i ≠ j ∧ target i = target j ↔ wave i j ∨ wave j i) ∧
    Parts before target ∧ shrink before target = fanGraph 1 5 ∧
    (fanGraph 1 5).IsMinor before ∧
    (∀ i j : Fin 3 ⊕ Fin 4,
      (completeBipartiteGraph (Fin 3) (Fin 4)).Adj i j ↔ Diagram.Forbidden.drawn false i j = true) ∧
    (completeBipartiteGraph (Fin 3) (Fin 4)).edgeFinset.card = 12 :=
  ⟨common, connected, four, parts, exact_shrink, minor, Diagram.Forbidden.first, twelve⟩

/-- A consequence of Lemma 4.3 for the edges between A and X. -/
theorem outside_edges {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} (hF : MinorClosed F)
    {s n : ℕ} (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)))
    (h2 : ¬ F _ (fanGraph s n)) :
    ∃ c' : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A X : Finset V), F V G →
      Disjoint A X → (G.induce ((Aᶜ : Finset V) : Set V)).Preconnected →
        arcs G X A ≤ s * X.card + c' * A.card := by
  obtain ⟨c', h⟩ := outside_bound hF h1 h2
  refine ⟨c', fun V _ G A X hG hd hA => ?_⟩
  have h3 := h V G A hG hA
  have h4 : ∀ x, (withinSet G A x).card = (nbr G x ∩ A).card := fun x =>
    congrArg card (by ext y; simp [and_comm])
  have h5 : ∑ x ∈ X, ((nbr G x ∩ A).card - s) ≤ ∑ x ∈ Aᶜ, ((nbr G x ∩ A).card - s) :=
    sum_le_sum_of_subset fun x hx => mem_compl.mpr (disjoint_right.mp hd hx)
  calc arcs G X A = ∑ x ∈ X, (nbr G x ∩ A).card := sum_congr rfl fun x _ => h4 x
    _ ≤ ∑ x ∈ X, (s + ((nbr G x ∩ A).card - s)) := sum_le_sum fun x _ => by omega
    _ = s * X.card + ∑ x ∈ X, ((nbr G x ∩ A).card - s) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    _ ≤ s * X.card + c' * A.card := by omega

/-- All three conclusions of Corollary 4.4. The same coefficient
is least in each of a), b) and c), allowing real constants. -/
theorem corollary_4_4_full {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ F V G) :
    (∃ s, LeastIndex F s) ∧ LeastIndex (fun _ _ G => G.IsPlanar) 2 ∧
      ∀ t : ℕ, 3 ≤ t → LeastIndex (fun _ _ G => G.IsKMinorFree t) (t - 3) :=
  least_in_classes hF h

/-- Corollary 4.4. If a class is closed under taking minors and does not contain all graphs, then
there is a smallest s for which the statements in Theorem 1.4 hold. -/
theorem corollary_4_4 {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ F V G) :
    ∃ s, LinearContacts F s ∧ ∀ t < s, ¬ LinearContacts F t :=
  smallest_coefficient hF h

/-- Corollary 4.4 for planar graphs, where the smallest s is two. -/
theorem corollary_4_4_planar :
    (LinearContacts (fun _ _ G => G.IsPlanar) 2 ∧
      ∀ s < 2, ¬ LinearContacts (fun _ _ G => G.IsPlanar) s) ∧
    (∀ n, (fanGraph 1 n).IsPlanar) ∧
    ¬ (completeBipartiteGraph (Fin 4) (Fin 3)).IsPlanar ∧ ¬ (fanGraph 2 3).IsPlanar :=
  ⟨planar_coefficient, fan_planar, not_planar⟩

/-- Corollary 4.4 for graphs without a K_t minor, with t = s + 3. The smallest s is t - 3. -/
theorem corollary_4_4_minor (s : ℕ) :
    LinearContacts (fun _ _ G => G.IsKMinorFree (s + 3)) s ∧
      ∀ t < s, ¬ LinearContacts (fun _ _ G => G.IsKMinorFree (s + 3)) t :=
  minor_coefficient s

/-- All the conclusions about the least s also apply when the constant c is real. -/
theorem corollary_4_4_constants {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (s : ℕ) :
    (LinearContacts F s ∧ ∀ u < s, ¬ LinearContacts F u) ↔
      (RealLinear F s ∧ ∀ u < s, ¬ RealLinear F u) := by
  have same (u : ℕ) : LinearContacts F u ↔ RealLinear F u :=
    ((paper_closed_classes hF u).out 0 2).trans ((real_closed_classes hF u).out 0 2).symm
  simp only [same]

open Diagram.Minors in
/-- Figure 14. The planar join, the two pairs of contracted edges,
and the two K₄ minors with the indicated thick edges. In panel b
the only missing pair in the quotient is v₃v₄. -/
theorem figure_minors :
    (fanGraph 1 5).IsPlanar ∧
    (∀ i j : Fin 2 ⊕ Fin 5, (fanGraph 1 5).Adj i j ↔ Diagram.Forbidden.drawn true i j = true) ∧
    (∀ i j, i ≠ j ∧ bip i = bip j ↔ wavy i j = true) ∧
    ((completeBipartiteGraph (Fin 3) (Fin 4)).Adj (.inl 2) (.inr 2) ∧
      bip (.inl 2) = 2 ∧ bip (.inr 2) = 3) ∧
    (∀ i j, (shrink (completeBipartiteGraph (Fin 3) (Fin 4)) bip).Adj i j ↔
      i ≠ j ∧ ¬ (i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3)) ∧
    (completeGraph (Fin 4)).IsMinor (completeBipartiteGraph (Fin 3) (Fin 4)) ∧
    (∀ i j, i ≠ j ∧ Diagram.Minors.fan i = Diagram.Minors.fan j ↔ wavy i j = true) ∧
    ((fanGraph 1 4).Adj (.inr 2) (.inr 3) ∧
      Diagram.Minors.fan (.inr 2) = 2 ∧ Diagram.Minors.fan (.inr 3) = 3) ∧
    shrink (fanGraph 1 4) Diagram.Minors.fan = completeGraph (Fin 4) ∧
    (completeGraph (Fin 4)).IsMinor (fanGraph 1 4) :=
  ⟨fan_planar 5, Diagram.Forbidden.second (k := 1), bip_pairs, bip_thick, five, bip_minor,
    fan_pairs, fan_thick, fan_four, Diagram.Minors.fan_minor⟩

/-! ## Section 5. Open problems

We prove the estimates on c and specialize Corollary 4.4 to t = 6.
-/

/-- For planar graphs and s = 2, four is the smallest real constant in Theorem 1.4a). -/
theorem planar_constant_real (c : ℝ) : (∀ (V C : Type) [Fintype V] [Fintype C]
    (G : SimpleGraph V) (f : V → C), G.IsPlanar → Parts G f → ∀ X : Finset V,
      (kSet G f X : ℝ) ≤ 2 * X.card + c * Fintype.card C) ↔ 4 ≤ c :=
  Contacts.planar_constant_real c

/-- The same result for a natural constant. -/
theorem planar_constant (c : ℕ) : (∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V)
    (f : V → C), G.IsPlanar → Parts G f → ∀ X : Finset V,
      kSet G f X ≤ 2 * X.card + c * Fintype.card C) ↔ 4 ≤ c :=
  Contacts.planar_constant c

/-- A lower bound for the constant c in Theorem 1.4a). If all parts are single vertices, then the
degrees in a graph of the class add up to at most (s + c)|V(G)|. -/
theorem constant_lower {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {s c : ℕ}
    (h : ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
      F V G → Parts G f → ∀ X : Finset V, kSet G f X ≤ s * X.card + c * Fintype.card C)
    (hG : F V G) : (∑ x, (nbr G x).card) ≤ (s + c) * Fintype.card V :=
  Contacts.constant_lower h hG

/-- In the class excluding K_t as a minor, the constant for the optimal
coefficient t − 3 must be at least t√(log t)/48 for all sufficiently large t. -/
theorem constant_growth {t : ℕ} (ht : 2 ^ (32 * 4 ^ 2) ≤ t) (c : ℝ)
    (h : ∀ (V C : Type) [Fintype V] [Fintype C]
      (G : SimpleGraph V) (f : V → C), G.IsKMinorFree t → Parts G f → ∀ X : Finset V,
        (kSet G f X : ℝ) ≤ ((t : ℝ) - 3) * X.card + c * Fintype.card C) :
    (t : ℝ) * Real.sqrt (Real.log t) ≤ 48 * c :=
  Contacts.constant_growth ht c h

/-- In the second open problem the smallest coefficient is three,
by Corollary 4.4 with t = 6. The constant c can be real. -/
theorem six_minor_coefficient :
    RealLinear (fun _ _ G => G.IsKMinorFree 6) 3 ∧
      ∀ s < 3, ¬ RealLinear (fun _ _ G => G.IsKMinorFree 6) s :=
  (corollary_4_4_constants (minorClosed_complete 6) 3).mp (corollary_4_4_minor 3)

/-- Lower bound beside the second question. For m ≥ q ≥ 4, append a universal vertex
in its own part to the example from Theorem 1.2 for m − 1 vertices and q − 1 parts.
The question of the exact maximum is left open. -/
theorem six_minor_example {m q : ℕ} (hm : q ≤ m) (hq : 4 ≤ q) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (G : SimpleGraph V) (f : V → C)
      (X : Finset V), G.IsKMinorFree 6 ∧ Parts G f ∧ Fintype.card C = q ∧ X.card = m ∧
        kSet G f X = 3 * m + 5 * q - 20 :=
  ApexExample.example_sum hm hq

end OneGraph

end SimpleGraph.Contacts.Short
