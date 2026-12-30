/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.MoveParts

/-!
# The neighborhood bound of Liu and Wood used in Lemma 4.3

We prove the required linear bound for a graph B with no K_{k,t} subgraph.
A bound D on the average degree of every minor gives the sufficient constant
D + t D^(k−1). The bound need not be optimal.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} [Fintype V] {B : SimpleGraph V} {A X : Finset V} {D s t : ℕ}

/-- A complete bipartite subgraph need not be induced. Thus only edges
between the two sets matter. In a simple graph these sets must be disjoint. -/
def NoBiclique (B : SimpleGraph V) (k t : ℕ) : Prop :=
  ∀ K T : Finset V, K.card = k → (∀ a ∈ K, ∀ b ∈ T, B.Adj a b) → T.card < t

/-- Each vertex of A has a separate label. -/
def markSet (A : Finset V) (v : V) : Option V := if v ∈ A then some v else none

theorem markSet_foreign (B : SimpleGraph V) {x : V} (hx : x ∉ A) :
    foreign B (markSet A) x = (nbr B x ∩ A).image some := by
  ext c
  rw [mem_foreign, mem_image]
  constructor
  · rintro ⟨hne, y, he, rfl⟩
    have hy : y ∈ A := by
      by_contra hn
      exact hne (by simp [markSet, hn, hx])
    exact ⟨y, mem_inter.mpr ⟨mem_nbr.mpr he, hy⟩, by simp [markSet, hy]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨he, ha⟩ := mem_inter.mp hy
    exact ⟨by simp [markSet, hx], y, mem_nbr.mp he, by simp [markSet, ha]⟩

/-- Contracting some vertices outside A into neighbors in A creates
disjoint stars. Restricting the centers gives a minor even if B − A is
disconnected. -/
theorem contracted_stars {g : V → Option V} (hg : Moved B (markSet A) none g)
    {W : Finset (Option V)} (hW : W ⊆ A.image some) :
    ((shrink B g).induce (W : Set (Option V))).IsMinor B := by
  have center {v : V} (hv : v ∈ A) : g v = some v :=
    (hg.fix (by simp [markSet, hv])).trans (by simp [markSet, hv])
  refine ⟨⟨fun i => {x | g x = i.val}, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨v, hv, e⟩ := mem_image.mp (hW i.property)
    exact ⟨v, (center hv).trans e⟩
  · intro i j h
    exact Set.disjoint_left.mpr fun x hi hj =>
      h (Subtype.ext ((show g x = i.val from hi).symm.trans hj))
  · intro i
    obtain ⟨v, hv, e⟩ := mem_image.mp (hW i.property)
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨v, (center hv).trans e⟩, ?_⟩
    rintro ⟨x, hx⟩
    change g x = i.val at hx
    by_cases h : x ∈ A
    · have eq := Option.some.inj ((center h).symm.trans (hx.trans e.symm))
      exact (show (⟨v, (center hv).trans e⟩ : {x | g x = i.val}) = ⟨x, hx⟩ from
        Subtype.ext eq.symm) ▸ Reachable.rfl
    have hne : g x ≠ markSet A x := by rw [hx, ← e]; simp [markSet, h]
    have hm := (hg x hne).2
    rw [markSet_foreign B h, hx, ← e] at hm
    obtain ⟨z, hz, eq⟩ := mem_image.mp hm
    obtain rfl := Option.some.inj eq
    exact (show (B.induce {x | g x = i.val}).Adj ⟨_, (center hv).trans e⟩ ⟨x, hx⟩ from
      (mem_nbr.mp (mem_inter.mp hz).1).symm).reachable
  · rintro i j ⟨_, x, y, hx, hy, he⟩
    exact ⟨x, hx, y, hy, he⟩

/-- The form of the Liu–Wood lemma used in the paper. All minor degree
bounds and the forbidden subgraph condition refer to B. -/
theorem liu_wood
    (density : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.IsMinor B →
      (∑ w, (nbr H w).card) ≤ D * Fintype.card W)
    (free : NoBiclique B (s + 1) t)
    (high : ∀ x ∈ X, x ∉ A ∧ s < (nbr B x ∩ A).card) :
    X.card ≤ (D + t * D ^ s) * A.card := by
  let I := A.image some
  have size : I.card = A.card := card_image_of_injective _ (Option.some_injective _)
  have outside : (none : Option V) ∉ I := by simp [I]
  have sub (x) (hx : x ∈ X) :
      markSet A x = none ∧ foreign B (markSet A) x ⊆ I := by
    rw [markSet_foreign B (high x hx).1]
    exact ⟨if_neg (high x hx).1, image_mono some inter_subset_right⟩
  -- Contract into A when this creates an edge. Otherwise the neighborhood
  -- in A is already a clique in the resulting minor.
  obtain ⟨g, hg, _, newEdges, complete⟩ := move_to_cliques outside X sub
  have sparse (W : Finset (Option V)) (hW : W ⊆ I) :
      arcs (shrink B g) W W ≤ D * W.card := by
    have h := density _ _ (contracted_stars hg hW)
    rw [arcs_induce] at h
    simpa using h
  have moved : (univ.filter fun x => g x ≠ markSet A x).card ≤ D * I.card := by
    have h := newEdges.trans (sparse I Subset.rfl)
    apply le_trans _ h
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    exact le_of_eq (congrArg Finset.card (by congr))
  have pick (x) (hx : x ∈ X) :
      ∃ K ⊆ foreign B (markSet A) x, K.card = s + 1 := by
    refine exists_subset_card_eq ?_
    rw [markSet_foreign B (high x hx).1, card_image_of_injective _ (Option.some_injective _)]
    exact (high x hx).2
  choose! κ hK hsize using pick
  have maps (x) (hx : x ∈ X.filter fun x => g x = markSet A x) :
      κ x ∈ cliques (shrink B g) I (s + 1) := by
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_cliques.mpr ⟨(hK x hx).trans (sub x hx).2, hsize x hx,
      fun a ha b hb => complete x hx he a (hK x hx ha) b (hK x hx hb)⟩
  have small (W : Finset (Option V)) (hW : W ⊆ I) (hw : W.Nonempty) :
      ∃ v ∈ W, (withinSet (shrink B g) W v).card ≤ D := small_vertex hw (sparse W hW)
  have left : (X.filter fun x => g x = markSet A x).card ≤ t * (D ^ s * I.card) := by
    refine (card_le_mul_card_image_of_maps_to maps _ fun K h => ?_).trans
      (Nat.mul_le_mul_left _ (cliques_card _ s I small))
    obtain ⟨hI, hk, _⟩ := mem_cliques.mp h
    -- At most t − 1 vertices can have the same chosen k neighbors.
    let U := A.filter fun v => some v ∈ K
    have hu : U.image some = K := by
      ext z
      constructor
      · rintro hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hv).2
      · intro hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (hI hz)
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hz⟩, rfl⟩
    have hc : U.card = s + 1 := by
      rw [← card_image_of_injective U (Option.some_injective _), hu, hk]
    refine (free U _ hc ?_).le
    intro a ha x hx
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    have hx' := (mem_filter.mp hx).1
    have h : some a ∈ foreign B (markSet A) x :=
      hK x hx' (ex.symm ▸ (mem_filter.mp ha).2)
    rw [markSet_foreign B (high x hx').1] at h
    obtain ⟨v, hv, eq⟩ := mem_image.mp h
    obtain rfl := Option.some.inj eq
    exact (mem_nbr.mp (mem_inter.mp hv).1).symm
  have right : (X.filter fun x => g x ≠ markSet A x).card ≤ D * I.card :=
    (card_le_card (filter_subset_filter _ (subset_univ X))).trans moved
  rw [← card_filter_add_card_filter_not (s := X) fun x => g x = markSet A x, ← size,
    add_mul, mul_assoc, add_comm]
  exact Nat.add_le_add right left

end SimpleGraph.Contacts
