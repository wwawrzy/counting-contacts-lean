/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Coefficients
import MdsLean.Contacts.ContactNotation
import MdsLean.Contacts.Linkage

/-!
# An example for graphs with no complete minor of order six

The planar example of Theorem 1.2 has m − 1 selected vertices and q − 1 parts.
Add one vertex adjacent to all old vertices and place it in a part of its own.
The old selected vertices contribute m − 1 additional contacts. The new vertex
has q − 1 contacts. The construction gives a lower bound only.
-/

open Finset
noncomputable section

namespace SimpleGraph.Contacts.ApexExample

variable {V C : Type} {G : SimpleGraph V} {f : V → C}

/-- The new vertex is the left summand. It is adjacent to every old vertex. -/
def graph (G : SimpleGraph V) : SimpleGraph (Unit ⊕ V) :=
  joined ⊥ G

/-- The left summand is a new part, and all old labels are retained. -/
def label (f : V → C) : Unit ⊕ V → Unit ⊕ C := Sum.map id f

/-- The old parts stay connected, and the new part is a singleton. -/
theorem parts (P : Parts G f) : Parts (graph G) (label f) := by
  apply parts_of_propagate
  · rintro (u | c)
    · exact ⟨.inl u, rfl⟩
    obtain ⟨x, rfl⟩ := P.onto c
    exact ⟨.inr x, rfl⟩
  rintro p (x | x) (y | y) he hx step
  · exact (Subsingleton.elim x y) ▸ hx
  · cases he
  · cases he
  exact P.propagate (p := fun v => p (.inr v)) (Sum.inr.inj he) hx
    (fun u v huv e => step (.inr u) (.inr v) (congrArg Sum.inr huv) e)

/-- Of the six disjoint branch sets at most one contains the new vertex.
The other five would form a complete minor in the planar graph. -/
theorem excludes_six (hG : G.IsPlanar) : (graph G).IsKMinorFree 6 := by
  rintro ⟨M⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 6, ∀ i, Sum.inl () ∈ M.branchSet i → i = p := by
    by_cases meets : ∃ i, Sum.inl () ∈ M.branchSet i
    · obtain ⟨p, h⟩ := meets
      refine ⟨p, fun i hi => ?_⟩
      by_contra ne
      exact Set.disjoint_left.mp (M.disjoint i p ne) hi h
    exact ⟨0, fun i hi => (meets ⟨i, hi⟩).elim⟩
  have miss (i : Fin 5) : Sum.inl () ∉ M.branchSet (p.succAbove i) :=
    fun h => Fin.succAbove_ne p i (hp _ h)
  let B (i : Fin 5) : Set V := {v | Sum.inr v ∈ M.branchSet (p.succAbove i)}
  have exists_old (i) : (B i).Nonempty := by
    obtain ⟨(v | v), hv⟩ := M.nonempty (p.succAbove i)
    · exact (miss i hv).elim
    exact ⟨v, hv⟩
  apply hG.1
  refine ⟨⟨B, exists_old, ?_, ?_, ?_⟩⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (M.disjoint _ _ (Fin.succAbove_right_injective.ne ne)) hi hj
  · intro i
    refine { preconnected := Wagner.linked_iff.mp ?_, nonempty := (exists_old i).to_subtype }
    intro P x y hx hy px step
    have link := Wagner.linked_iff.mpr (M.connected (p.succAbove i)).preconnected
    refine link (Sum.elim (fun _ => False) P) (.inr x) (.inr y) hx hy px ?_
    rintro (u | u) (v | v) hu hv edge pu
    · exact pu
    · exact False.elim pu
    · exact (miss i hv).elim
    exact step u v hu hv edge pu
  · intro i j e
    have ne : p.succAbove i ≠ p.succAbove j := Fin.succAbove_right_injective.ne e.ne
    obtain ⟨(u | u), hu, (v | v), hv, edge⟩ := M.adjacent _ _ ne
    · exact (miss i hu).elim
    · exact (miss i hu).elim
    · exact (miss j hv).elim
    exact ⟨u, hu, v, hv, edge⟩

open Classical in
/-- Keep the chosen vertices and add the new vertex. -/
def chosen (X : Finset V) : Finset (Unit ⊕ V) := insert (.inl ()) (X.image Sum.inr)

theorem chosen_card (X : Finset V) : (chosen X).card = X.card + 1 := by
  classical
  rw [chosen, card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inr_injective]

variable [Fintype V]

/-- Each old vertex gains precisely the new part as a contact. -/
theorem old_contacts (G : SimpleGraph V) (f : V → C) (x : V) :
    k (graph G) (label f) (.inr x) = k G f x + 1 := by
  classical
  have eq : foreign (graph G) (label f) (.inr x) =
      insert (.inl ()) ((foreign G f x).image (Sum.inr : C → Unit ⊕ C)) := by
    ext z
    cases z with
    | inl v => simp [mem_foreign, Sum.exists, graph, joined, label]
    | inr c => simp [mem_foreign, Sum.exists, graph, joined, label]
  unfold k
  rw [eq, card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inr_injective]

variable [Fintype C]

/-- Every old part is nonempty, so the new vertex meets every old part. -/
theorem new_contacts (P : Parts G f) :
    k (graph G) (label f) (.inl ()) = Fintype.card C := by
  classical
  have eq : foreign (graph G) (label f) (.inl ()) =
      univ.image (Sum.inr : C → Unit ⊕ C) := by
    ext z
    cases z with
    | inl v => simp [mem_foreign, label]
    | inr c =>
      obtain ⟨x, rfl⟩ := P.onto c
      simp only [mem_foreign, mem_image, mem_univ, true_and, Sum.inr.injEq, exists_eq]
      exact iff_true_intro ⟨by simp [label], .inr x, trivial, rfl⟩
  unfold k
  rw [eq, card_image_of_injective _ Sum.inr_injective, card_univ]

/-- The extra contacts come from the old chosen vertices and from the new vertex. -/
theorem total (P : Parts G f) (X : Finset V) :
    kSet (graph G) (label f) (chosen X) = kSet G f X + X.card + Fintype.card C := by
  classical
  unfold kSet chosen
  rw [sum_insert (by simp), new_contacts P, sum_image Sum.inr_injective.injOn]
  simp only [old_contacts, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

/-- The example in the second question. This proves attainment of the stated lower
bound, without making any assertion about the exact maximum. -/
theorem example_sum {m q : ℕ} (hm : q ≤ m) (hq : 4 ≤ q) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (G : SimpleGraph V) (f : V → C)
      (X : Finset V), G.IsKMinorFree 6 ∧ Parts G f ∧ Fintype.card C = q ∧ X.card = m ∧
        kSet G f X = 3 * m + 5 * q - 20 := by
  -- Apply Theorem 1.2 with m − 1 vertices and q − 1 parts.
  obtain ⟨V, C, _, _, G, f, X, hG, P, hc, hx, value⟩ :=
    first_attained (m := m - 1) (q := q - 1) (by omega) (by omega)
  -- Add a universal vertex in its own part, also to the chosen set.
  refine ⟨Unit ⊕ V, Unit ⊕ C, inferInstance, inferInstance, graph G, label f,
    chosen X, excludes_six hG, parts P, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_unit, hc]
    omega
  · rw [chosen_card, hx]
    omega
  · rw [total P, hc, hx, kSet, value]
    omega

end SimpleGraph.Contacts.ApexExample
