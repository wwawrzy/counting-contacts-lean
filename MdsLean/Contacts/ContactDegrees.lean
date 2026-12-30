/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Internal
import MdsLean.Contacts.Components
import MdsLean.Contacts.BipartitePlanar

/-!
# Fact 2.3. The degree sum and its equality case

On the full vertex set, the q connected parts need at least |V(H)| − q
edges. All these edges lie in H[X], since the other parts are singletons.
Each of their two ends accounts for one neighbor that cannot give a contact.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] {G : SimpleGraph V} {f : V → C} {X : Finset V}

/-- The spanning subgraph consisting of the edges inside parts. -/
def inParts (G : SimpleGraph V) (f : V → C) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ f w = f v
  symm := fun _ _ e => ⟨e.1.symm, e.2.symm⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The spanning trees of the parts supply n − q distinct internal edges. -/
theorem inside_lower [Fintype C] (P : Parts G f) :
    Fintype.card V - Fintype.card C ≤ (inParts G f).edgeFinset.card := by
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  have count := F.tree_sum hr hR
  let W : Finset V := univ
  let incl : ↥W ↪ V := Function.Embedding.subtype _
  have sub : (F.restricted W).edgeFinset.map incl.sym2Map ⊆ (inParts G f).edgeFinset := by
    intro e he
    obtain ⟨a, edge, rfl⟩ := mem_map.mp he
    induction a using Sym2.inductionOn with
    | _ v w =>
      have h : (F.restricted W).Adj v w := mem_edgeFinset.mp edge
      exact mem_edgeFinset.mpr
        ⟨F.subgraph W h, (F.one_part W (.cons h .nil)).symm⟩
  have inside : F.inside W = univ \ R := by
    ext x
    simp [F.mem_inside, W]
  have edges := card_le_card sub
  rw [card_map, F.edges, inside] at edges
  omega

/-- An internal edge contributes one neighbor at each end. -/
theorem twice_inside (G : SimpleGraph V) (f : V → C) :
    2 * (inParts G f).edgeFinset.card = internal G f := by
  have neighbors (v : V) : nbr (inParts G f) v = own G f univ v := by
    ext w
    simp only [mem_nbr, mem_own, mem_univ, true_and]
    rfl
  rw [← degree_edge_count]
  exact sum_congr rfl fun v _ => congrArg card (neighbors v)

/-- Each contact is a label on at least one neighbor outside the vertex's part. -/
theorem other_image (G : SimpleGraph V) (f : V → C) (x : V) :
    (other G f univ x).image f = foreign G f x := by
  ext c
  rw [mem_image, mem_foreign]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(mem_other.mp hy).2, y, (mem_other.mp hy).1.2, rfl⟩
  · rintro ⟨hn, y, he, rfl⟩
    exact ⟨y, mem_other.mpr ⟨⟨mem_univ _, he⟩, hn⟩, rfl⟩

/-- For x in X, every neighbor of x in its own part lies in X. -/
theorem degree_split (G : SimpleGraph V) (hY : Separate f X) {x : V} (hx : x ∈ X) :
    (own G f X x).card + (other G f univ x).card = (nbr G x).card := by
  have he : own G f X x = own G f univ x := by
    ext y
    simp only [mem_own, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hY.same_in hx h.2, h.1⟩, h.2⟩⟩
  rw [he, split_within, show withinSet G univ x = nbr G x from rfl]

/-- Fact 2.3. The added term on the left avoids truncated subtraction. Equality
forces the labels on *all* neighbors outside the part of x to be distinct. -/
theorem contact_degrees [Fintype C] (P : Parts G f) (hY : Separate f X) :
    (∑ x ∈ X, k G f x) + 2 * (Fintype.card V - Fintype.card C) ≤ ∑ x ∈ X, (nbr G x).card ∧
    ((∑ x ∈ X, k G f x) + 2 * (Fintype.card V - Fintype.card C) = ∑ x ∈ X, (nbr G x).card →
      ∀ x ∈ X, Set.InjOn f {y | G.Adj x y ∧ f y ≠ f x}) := by
  -- All q spanning trees together supply at least |V(H)| − q internal edges.
  have edges := inside_lower P
  -- No internal edge meets a vertex of Y, which is a part by itself.
  have locations := hY.internal_eq G
  -- Both incidences occur in the sum of degrees over X.
  have hown : 2 * (Fintype.card V - Fintype.card C) ≤ ∑ x ∈ X, (own G f X x).card := by
    have twice := Nat.mul_le_mul_left 2 edges
    rwa [twice_inside, locations] at twice
  have hd := sum_congr (s₁ := X) rfl fun x hx => degree_split G hY hx
  rw [sum_add_distrib] at hd
  have le (x : V) (_ : x ∈ X) : k G f x ≤ (other G f univ x).card := by
    rw [k, ← other_image]
    exact card_image_le
  have hs := sum_le_sum le
  refine ⟨by omega, fun he x hx => ?_⟩
  -- With equality, counting labels instead of neighbors loses nothing at x.
  have totals : (∑ x ∈ X, k G f x) = ∑ x ∈ X, (other G f univ x).card := by omega
  have heq := (sum_eq_sum_iff_of_le le).mp totals x hx
  rw [k, ← other_image] at heq
  have hi := card_image_iff.mp heq
  simpa only [Set.InjOn, mem_coe, mem_other, mem_univ, true_and, Set.mem_setOf_eq] using hi

end SimpleGraph.Contacts
