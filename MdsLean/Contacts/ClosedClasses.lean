/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.MoveParts

/-!
# Theorem 1.4. The first two implications

For a) → b) apply the sum bound to the vertices with more than s contacts.
For b) → c) choose n > c(s + 2). Take the path as one part in the join,
then take the star as one part in the complete bipartite graph. In each
case all n specified vertices have exactly s + 1 contacts.
The last implication and the equivalence are in ClassCounting.lean.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop} {s n : ℕ}

/-- Statement a) of Theorem 1.4. -/
def LinearContacts (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
    F V G → Parts G f → ∀ X : Finset V, (∑ x ∈ X, k G f x) ≤ s * X.card + c * Fintype.card C

/-- Statement b) of Theorem 1.4. -/
def FewVertices (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (f : V → C),
    F V G → Parts G f → (heavy G f (s + 1)).card ≤ c * Fintype.card C

/-- Statement c) of Theorem 1.4. -/
def WithoutBoth (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s : ℕ) : Prop :=
  ∃ n, 1 ≤ n ∧ ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)) ∧ ¬ F _ (fanGraph s n)

/-- Statement a) implies b) with the same constant. -/
theorem LinearContacts.few (h : LinearContacts F s) : FewVertices F s := by
  obtain ⟨c, limit⟩ := h
  refine ⟨c, fun V C _ _ G f hG P => ?_⟩
  let X := heavy G f (s + 1)
  have lower : (s + 1) * X.card ≤ ∑ x ∈ X, k G f x := heavy_sum_le G f (s + 1)
  have upper := limit V C G f hG P X
  change X.card ≤ _
  rw [Nat.add_mul, one_mul] at lower
  omega

/-- The path is a part and the other vertices are parts on their own. -/
def fanPart (s n : ℕ) : Fin (s + 1) ⊕ Fin n → Option (Fin (s + 1))
  | .inl i => some i
  | .inr _ => none

theorem fanPart_parts (s : ℕ) (hn : 1 ≤ n) : Parts (fanGraph s n) (fanPart s n) := by
  refine parts_of_propagate ?_ ?_
  · rintro (_ | i)
    · exact ⟨.inr ⟨0, hn⟩, rfl⟩
    · exact ⟨.inl i, rfl⟩
  rintro p (i | i) (j | j) h hp step
  · exact Option.some.inj h ▸ hp
  · cases h
  · cases h
  · obtain ⟨w⟩ := pathGraph_preconnected n i j
    induction w with
    | nil => exact hp
    | @cons a b _ he _ ih => exact ih rfl (step (.inr a) (.inr b) rfl he hp)

theorem fanPart_contacts (s n : ℕ) (j : Fin n) :
    s + 1 ≤ k (fanGraph s n) (fanPart s n) (.inr j) := by
  have h : (univ.image (some : Fin (s + 1) → Option (Fin (s + 1)))).card = s + 1 := by
    rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
  refine h.ge.trans (card_le_card fun c hc => ?_)
  obtain ⟨i, _, rfl⟩ := mem_image.mp hc
  exact mem_foreign.mpr ⟨Option.some_ne_none i, .inl i, trivial, rfl⟩

/-- Each of the n path vertices has all s + 1 other parts as contacts. -/
theorem fan_exact (s n : ℕ) (j : Fin n) :
    k (fanGraph s n) (fanPart s n) (.inr j) = s + 1 := by
  refine le_antisymm ?_ (fanPart_contacts s n j)
  have h := k_le_labels (fanGraph s n) (fanPart s n) (.inr j)
  rw [Fintype.card_option, Fintype.card_fin] at h
  omega

/-- One vertex on the first side and the whole second side form a part. -/
def starPart (s n : ℕ) : Fin (s + 2) ⊕ Fin n → Fin (s + 2)
  | .inl i => i
  | .inr _ => 0

theorem starPart_parts (s n : ℕ) :
    Parts (completeBipartiteGraph (Fin (s + 2)) (Fin n)) (starPart s n) := by
  refine parts_of_propagate (fun c => ⟨.inl c, rfl⟩) ?_
  rintro p (i | i) (j | j) h hp step
  · exact (show i = j from h) ▸ hp
  · exact step _ _ h (by simp) hp
  · exact step _ _ h (by simp) hp
  · exact step (.inl 0) (.inr j) rfl (by simp) (step (.inr i) (.inl 0) rfl (by simp) hp)

theorem starPart_contacts (s n : ℕ) (j : Fin n) :
    s + 1 ≤ k (completeBipartiteGraph (Fin (s + 2)) (Fin n)) (starPart s n) (.inr j) := by
  have h : (univ.erase (0 : Fin (s + 2))).card = s + 1 := by simp
  rw [← h]
  refine card_le_card fun c hc => mem_foreign.mpr ⟨(mem_erase.mp hc).1, .inl c, by simp, rfl⟩

/-- The same count holds at all n leaves in the part containing a star. -/
theorem star_exact (s n : ℕ) (j : Fin n) :
    k (completeBipartiteGraph (Fin (s + 2)) (Fin n)) (starPart s n) (.inr j) = s + 1 := by
  refine le_antisymm ?_ (starPart_contacts s n j)
  have h := k_le_labels (completeBipartiteGraph _ _) (starPart s n) (.inr j)
  rw [Fintype.card_fin] at h
  omega

/-- Count the vertices on the second side of the partition. -/
theorem second_side {W C : Type} [Fintype W] [Fintype C] {G : SimpleGraph (W ⊕ Fin n)}
    {f : W ⊕ Fin n → C} (hk : ∀ j, k G f (.inr j) = s + 1) :
    n ≤ (heavy G f (s + 1)).card := by
  have count : (univ.image (Sum.inr : Fin n → W ⊕ Fin n)).card = n := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  refine count.ge.trans (card_le_card ?_)
  intro x hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  exact mem_heavy.mpr (hk j).ge

/-- Statement b) implies c). Either of the two indicated partitions
would give at least n vertices with more than s contacts. -/
theorem FewVertices.without (h : FewVertices F s) : WithoutBoth F s := by
  obtain ⟨c, limit⟩ := h
  let n := c * (s + 2) + 1
  have large : c * (s + 2) < n := Nat.lt_succ_self _
  have one : 1 ≤ n := by omega
  have no_path : ¬ F _ (fanGraph s n) := by
    intro hG
    have low := second_side (fan_exact s n)
    have high := limit _ _ _ _ hG (fanPart_parts s one)
    rw [Fintype.card_option, Fintype.card_fin] at high
    exact (not_le_of_gt large) (low.trans high)
  have no_star : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n)) := by
    intro hG
    have low := second_side (star_exact s n)
    have high := limit _ _ _ _ hG (starPart_parts s n)
    rw [Fintype.card_fin] at high
    exact (not_le_of_gt large) (low.trans high)
  exact ⟨n, one, no_star, no_path⟩

end SimpleGraph.Contacts
