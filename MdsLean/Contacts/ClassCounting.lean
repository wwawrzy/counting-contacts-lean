/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.BetweenGraph
import MdsLean.Contacts.PartMinor
import MdsLean.Contacts.ClosedClasses

/-!
# Theorem 1.4. Counting the contacts of all vertices with more than s contacts

The vertices of one part P are kept separate. All other parts adjacent to P
form a set A of contracted vertices. Lemma 4.3 controls the number of vertices
in P that have more than s neighbors in A. Mader's bound is then applied on
these vertices together with A and once more to the quotient graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {s d c' : ℕ}
  {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}

/-- Apply the outside bound to a specified subset R of the vertices counted
in Lemma 4.3. Use membership in A to express the complement. -/
theorem OutsideBound.count (outside : OutsideBound F s c') (hG : F V G) {A R : Finset V}
    (connected : (G.induce {z | z ∉ A}).Preconnected) (disj : Disjoint R A)
    (high : ∀ z ∈ R, s < (withinSet G A z).card) : R.card ≤ c' * A.card := by
  have eq : ((Aᶜ : Finset V) : Set V) = {z | z ∉ A} := by ext; simp
  rw [← eq] at connected
  refine le_trans (card_le_card ?_) (outside _ G A hG connected)
  intro x hx
  refine mem_filter.mpr ⟨mem_compl.mpr (Finset.disjoint_left.mp disj hx), ?_⟩
  rw [show nbr G x ∩ A = withinSet G A x from by ext; simp [and_comm]]
  exact high x hx

set_option maxHeartbeats 800000 in
/-- Count the vertices in P that have more than s contacts, then their edges to A. -/
theorem part_heavy_sum (hF : MinorClosed F) (bound : DegreeBound F (2 * d))
    (outside : OutsideBound F s c') (hG : F V G) (P : Parts G f) (p : C) :
    (∑ x ∈ (heavy G f (s + 1)).filter (fun x => f x = p), k G f x) ≤
      d * (c' + 1) * (nbr (shrink G f) p).card := by
  let H := PartMinor.graph G f p
  let A := PartMinor.left G f p
  have hH : F _ H := hF _ _ _ _ hG (PartMinor.minor P p)
  let X := (heavy G f (s + 1)).filter (fun x => f x = p)
  let j : X → PartMinor.Nodes G f p := fun x => .inr ⟨x.val, (mem_filter.mp x.property).2⟩
  have inj : Function.Injective j := by
    intro x y he
    have hi := Sum.inr.inj he
    exact Subtype.ext (congrArg (fun z : PartMinor.verticesAt f p => z.val) hi)
  let R := univ.image j
  have mem (x : X) : j x ∈ Aᶜ := PartMinor.right_mem G (p := p) (f := f) ⟨x.val, (mem_filter.mp x.property).2⟩
  have row (x : X) : (nbr H (j x) ∩ A).card = k G f x.val :=
    PartMinor.contacts G (p := p) (f := f) ⟨x.val, (mem_filter.mp x.property).2⟩
  have disj : Disjoint R A := by
    refine Finset.disjoint_left.mpr fun z hz => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact mem_compl.mp (mem x)
  have count : R.card ≤ c' * A.card := by
    have conn := PartMinor.connected P p
    have eq : (↑(Aᶜ : Finset (PartMinor.Nodes G f p)) : Set _) = {z | z ∉ A} := by ext; simp
    refine outside.count hH ?_ disj ?_
    · rw [← eq]; exact conn
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    rw [show withinSet H A (j x) = nbr H (j x) ∩ A from by ext; simp [and_comm], row]
    exact mem_heavy.mp (mem_filter.mp x.property).1
  calc
    (∑ x ∈ X, k G f x) = arcs H R A := by
      rw [arcs, show R = univ.image j from rfl, sum_image inj.injOn, ← sum_coe_sort X]
      refine sum_congr rfl fun x _ => ?_
      rw [← row x]
      exact congrArg Finset.card (by ext z; simp [and_comm])
    _ ≤ d * (R.card + A.card) := between_le hF bound hH disj
    _ ≤ d * (c' * A.card + A.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right count _)
    _ = _ := by rw [← PartMinor.size G f p]; change _ = _ * A.card; ring

/-- Sum over all parts. The sum of the degrees of Q is twice its number of edges. -/
theorem all_heavy_sum (hF : MinorClosed F) (bound : DegreeBound F (2 * d))
    (outside : OutsideBound F s c') (hG : F V G) (P : Parts G f) :
    (∑ x ∈ heavy G f (s + 1), k G f x) ≤ 2 * d ^ 2 * (c' + 1) * Fintype.card C := by
  obtain ⟨twice, quotient⟩ := quotient_edges hF bound hG P
  calc
    (∑ x ∈ heavy G f (s + 1), k G f x) =
        ∑ p, ∑ x ∈ (heavy G f (s + 1)).filter (fun x => f x = p), k G f x :=
      (sum_fiberwise _ f _).symm
    _ ≤ ∑ p, d * (c' + 1) * (nbr (shrink G f) p).card :=
      sum_le_sum fun p _ => part_heavy_sum hF bound outside hG P p
    _ = d * (c' + 1) * ∑ p, (nbr (shrink G f) p).card := (mul_sum _ _ _).symm
    _ = d * (c' + 1) * (2 * (shrink G f).edgeFinset.card) := by rw [twice]
    _ ≤ d * (c' + 1) * (2 * (d * Fintype.card C)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ quotient)
    _ = _ := by ring

/-- Implication c) → a). Add at most s contacts for each remaining vertex. -/
theorem linear_of_outside (hF : MinorClosed F) (h : WithoutBoth F s) : LinearContacts F s := by
  obtain ⟨n, _, h1, h2⟩ := h
  obtain ⟨c', d, outside, _, bound⟩ := outside_density hF h1 h2
  refine ⟨2 * d ^ 2 * (c' + 1), fun V C _ _ G f hG P X => ?_⟩
  have total := all_heavy_sum hF bound outside hG P
  let L := X.filter fun x => k G f x ≤ s
  let R := X.filter fun x => ¬ k G f x ≤ s
  have low : (∑ x ∈ L, k G f x) ≤ s * X.card := by
    calc
      _ ≤ ∑ _x ∈ L, s := sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ = s * L.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ X))
  have sub : R ⊆ heavy G f (s + 1) := fun x hx => mem_heavy.mpr (lt_of_not_ge (mem_filter.mp hx).2)
  rw [← sum_filter_add_sum_filter_not X (fun x => k G f x ≤ s)]
  exact Nat.add_le_add low ((sum_le_sum_of_subset sub).trans total)

/-- Theorem 1.4 in the order a) → b) → c) → a). -/
theorem paper_closed_classes (hF : MinorClosed F) (s : ℕ) :
    [LinearContacts F s, FewVertices F s, WithoutBoth F s].TFAE := by
  tfae_have 1 → 2 := LinearContacts.few
  tfae_have 2 → 3 := FewVertices.without
  tfae_have 3 → 1 := linear_of_outside hF
  tfae_finish

end SimpleGraph.Contacts
