/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.MoveParts
import MdsLean.Contacts.Growth

/-!
# Lemma 4.3. Contracting onto marked common neighbors

All labels except the one for G − A remain single vertices. Within G − A
we contract one unmarked vertex at a time into a marked neighbor.
The vertices in A stay fixed, and each marked vertex retains its edges to A.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
  {V : Type} [Fintype V] {G : SimpleGraph V} {s n : ℕ} {A K T : Finset V}

/-- No k = s + 1 vertices in A have more than n^n common neighbors
outside A, provided G − A is connected. The vertices in T are marked. -/
theorem marked_neighbors (hF : MinorClosed F) (hG : F V G)
    (h1 : ¬ F _ (completeBipartiteGraph (Fin (s + 2)) (Fin n))) (h2 : ¬ F _ (fanGraph s n))
    (hA : (G.induce ((Aᶜ : Finset V) : Set V)).Preconnected)
    (hK : K ⊆ A) (hk : K.card = s + 1) (hT : ∀ x ∈ T, x ∉ A)
    (edges : ∀ a ∈ K, ∀ b ∈ T, G.Adj a b) : T.card ≤ n ^ n := by
  by_contra! hlarge
  obtain ⟨z, hz⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
  have hne : (Aᶜ : Finset V).Nonempty := ⟨z, mem_compl.mpr (hT z hz)⟩
  -- every vertex of A is a part on its own, and the other vertices form one part
  let g : V → Option A := fun x => if h : x ∈ A then some ⟨x, h⟩ else none
  have gA {x : V} (h : x ∈ A) : g x = some ⟨x, h⟩ := dif_pos h
  have gn {x : V} (h : x ∉ A) : g x = none := dif_neg h
  have gnone {x : V} : g x = none ↔ x ∉ A :=
    ⟨fun h hx => by rw [gA hx] at h; exact Option.some_ne_none _ h, gn⟩
  have P : Parts G g := by
    refine parts_of_propagate ?_ ?_
    · rintro (_ | a)
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, gn (mem_compl.mp hx)⟩
      · exact ⟨a.val, gA a.property⟩
    intro p a b hab ha step
    by_cases h : a ∈ A
    · rw [gA h] at hab
      have hb : b ∈ A := by
        by_contra hb
        rw [gn hb] at hab
        exact Option.some_ne_none _ hab
      rw [gA hb] at hab
      have e : a = b := congrArg Subtype.val (Option.some.inj hab)
      exact e ▸ ha
    · have hb : b ∉ A := by
        rw [gn h] at hab
        exact gnone.mp hab.symm
      obtain ⟨w⟩ := hA ⟨a, by simpa using h⟩ ⟨b, by simpa using hb⟩
      have go : ∀ (u v : ((Aᶜ : Finset V) : Set V)), (G.induce ((Aᶜ : Finset V) : Set V)).Walk u v →
          p u.val → p v.val := by
        intro u v w
        induction w with
        | nil => exact id
        | @cons u v _ he _ ih =>
          intro hu
          refine ih (step u.val v.val ?_ he hu)
          rw [gn (by simpa using u.property), gn (by simpa using v.property)]
      exact go _ _ w ha
  -- Keep exactly the marked vertices and A.
  let R := A ∪ T
  have roots : ∀ c, ∃ v ∈ R, g v = c := by
    rintro (_ | a)
    · exact ⟨z, mem_union_right _ hz, gn (hT z hz)⟩
    exact ⟨a.val, mem_union_left _ a.property, gA a.property⟩
  obtain ⟨moves⟩ := P.grow ⟨z, mem_union_right _ hz⟩ roots
  let H := shrink G moves.rep
  let M := {r : R | g r.val = none}
  have Q : Parts H (fun r : R => g r.val) := P.shrink moves.pieces.onto moves.rep_label
  have conn : (H.induce M).Preconnected := Q.conn none
  have marked (r : M) : r.val.val ∈ T :=
    (mem_union.mp r.val.property).resolve_left (gnone.mp r.property)
  -- The induced graph outside A has exactly the marked vertices.
  let mark : T ≃ M :=
    { toFun := fun x => ⟨⟨x.val, mem_union_right _ x.property⟩, gn (hT _ x.property)⟩
      invFun := fun r => ⟨r.val.val, marked r⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have order : Fintype.card M = T.card := by
    rw [← Fintype.card_congr mark, Fintype.card_coe]
  have many : n ^ n < Fintype.card M := hlarge.trans_eq order.symm
  -- Delete all other vertices of A and all edges inside K.
  let e : Fin (s + 1) ≃ K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])).symm
  let left : Fin (s + 1) → R := fun i => ⟨(e i).val, mem_union_left _ (hK (e i).property)⟩
  have cross (i) (r : M) : H.Adj (left i) r.val := by
    have he := edges _ (e i).property _ (marked r)
    exact ⟨fun h => he.ne (congrArg Subtype.val h), _, _, moves.rep_root (left i),
      moves.rep_root r.val, he⟩
  have model : (joined (⊥ : SimpleGraph (Fin (s + 1))) (H.induce M)).IsMinor G := by
    refine IsMinor.trans (minor_of_map (φ := Sum.elim left (fun r : M => r.val)) ?_ ?_)
      (Wagner.quotient_minor moves.pieces)
    · rintro (i | r) (j | t) h
      · exact congrArg Sum.inl (e.injective (Subtype.ext (congrArg (fun r : R => r.val) h)))
      · exact ((cross i t).ne h).elim
      · exact ((cross j r).ne h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · rintro (i | r) (j | t) he
      · exact (he : False).elim
      · exact cross i t
      · exact (cross j r).symm
      · exact he
  -- A star supplies the extra vertex of K_{s+2,n}. A path supplies I_{s+1} ∨ P_n.
  rcases star_or_path conn many with ⟨o, ho⟩ | ⟨p, hp, path⟩
  · exact h1 (hF _ _ _ _ hG ((star_minor ho).trans model))
  · exact h2 (hF _ _ _ _ hG ((fan_minor hp path).trans model))

end SimpleGraph.Contacts
