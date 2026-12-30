/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.MoveParts

/-!
# The minor used for one part in Theorem 1.4

The left vertices are the other parts with a neighbor in P. The right
vertices are the individual vertices of P. Edges among the right vertices
are retained, so deleting the left side leaves a connected graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace PartMinor

variable {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C} {p : C}

abbrev labelsAt (G : SimpleGraph V) (f : V → C) (p : C) := ↥(nbr (shrink G f) p)
abbrev verticesAt (f : V → C) (p : C) := {v : V // f v = p}
abbrev Nodes (G : SimpleGraph V) (f : V → C) (p : C) := labelsAt G f p ⊕ verticesAt f p

def graph (G : SimpleGraph V) (f : V → C) (p : C) : SimpleGraph (Nodes G f p) where
  Adj
    | .inl c, .inl d => (shrink G f).Adj c.val d.val
    | .inr x, .inr y => G.Adj x.val y.val
    | .inl c, .inr x => c.val ∈ foreign G f x.val
    | .inr x, .inl c => c.val ∈ foreign G f x.val
  symm := by
    rintro (c | x) (d | y) h
    exacts [h.symm, h, h, h.symm]
  loopless := ⟨by
    rintro (c | x) he
    exacts [he.ne rfl, he.ne rfl]⟩

/-- Contract all other parts, and retain only the ones adjacent to P. -/
theorem minor (P : Parts G f) (p : C) : (graph G f p).IsMinor G := by
  let S : Nodes G f p → Set V
    | .inl c => {v | f v = c.val}
    | .inr x => {x.val}
  have away (c : labelsAt G f p) : p ≠ c.val := (mem_nbr.mp c.property).ne
  refine ⟨⟨S, ?_, ?_, ?_, ?_⟩⟩
  · rintro (c | x)
    · exact P.onto _
    exact ⟨_, rfl⟩
  · rintro (c | x) (d | y) ne <;> refine Set.disjoint_left.mpr fun v h k => ?_
    · exact ne (congrArg Sum.inl (Subtype.ext ((show f v = c.val from h).symm.trans k)))
    · have eq : v = y.val := k
      exact away c (y.property.symm.trans ((congrArg f eq.symm).trans h))
    · have eq : v = x.val := h
      exact away d (x.property.symm.trans ((congrArg f eq.symm).trans k))
    exact ne (congrArg Sum.inr (Subtype.ext ((show v = x.val from h).symm.trans k)))
  · rintro (c | x)
    · obtain ⟨v, hv⟩ := P.onto c.val
      exact { preconnected := P.conn c.val, nonempty := ⟨⟨v, hv⟩⟩ }
    have : Nonempty (S (.inr x)) := ⟨⟨_, rfl⟩⟩
    have : Subsingleton (S (.inr x)) := ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
    exact Connected.of_subsingleton
  · rintro (c | x) (d | y) h
    · obtain ⟨_, v, w, hv, hw, he⟩ := h
      exact ⟨v, hv, w, hw, he⟩
    · obtain ⟨_, v, he, hv⟩ := mem_foreign.mp (show c.val ∈ foreign G f y.val from h)
      exact ⟨v, hv, _, rfl, he.symm⟩
    · obtain ⟨_, v, he, hv⟩ := mem_foreign.mp (show d.val ∈ foreign G f x.val from h)
      exact ⟨_, rfl, v, hv, he⟩
    exact ⟨_, rfl, _, rfl, h⟩

def left (G : SimpleGraph V) (f : V → C) (p : C) : Finset (Nodes G f p) := univ.image Sum.inl

omit [Fintype V] in
theorem size (G : SimpleGraph V) (f : V → C) (p : C) :
    (left G f p).card = (nbr (shrink G f) p).card := by
  rw [left, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe]

theorem right_mem (G : SimpleGraph V) (x : verticesAt f p) :
    (Sum.inr x : Nodes G f p) ∈ (left G f p)ᶜ := by simp [left]

/-- After deleting A, the paths inside P still connect all remaining vertices. -/
theorem connected (P : Parts G f) (p : C) :
    ((graph G f p).induce (↑((left G f p)ᶜ : Finset (Nodes G f p)) : Set (Nodes G f p))).Preconnected := by
  let W := (↑((left G f p)ᶜ : Finset (Nodes G f p)) : Set (Nodes G f p))
  let j : verticesAt f p → W := fun x => ⟨.inr x, right_mem G x⟩
  have onto : Function.Surjective j := by
    rintro ⟨c | x, hx⟩
    · exact (mem_compl.mp hx (mem_image_of_mem Sum.inl (mem_univ c))).elim
    exact ⟨x, rfl⟩
  intro u v
  obtain ⟨a, rfl⟩ := onto u
  obtain ⟨b, rfl⟩ := onto v
  let lift : (G.induce {x | f x = p}) →g ((graph G f p).induce W) :=
    ⟨j, fun he => he⟩
  exact (P.conn p a b).map lift

theorem subset (G : SimpleGraph V) {x : V} (hx : f x = p) :
    foreign G f x ⊆ nbr (shrink G f) p := by
  intro c hc
  obtain ⟨hn, y, he, hy⟩ := mem_foreign.mp hc
  exact mem_nbr.mpr ⟨fun e => hn (e.symm.trans hx.symm), x, y, hx, hy, he⟩

/-- Each different contact gives exactly one neighbor in A. -/
theorem contacts (G : SimpleGraph V) (x : verticesAt f p) :
    (nbr (graph G f p) (.inr x) ∩ left G f p).card = k G f x.val := by
  let b := fun z : Nodes G f p => z.elim (fun c => c.val) (fun _ => p)
  unfold k
  refine card_bij (fun z _ => b z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨he, ha⟩ := mem_inter.mp hz
    obtain ⟨c, _, rfl⟩ := mem_image.mp ha
    exact mem_nbr.mp he
  · intro v hv w hw e
    obtain ⟨c, _, rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    obtain ⟨d, _, rfl⟩ := mem_image.mp (mem_inter.mp hw).2
    exact congrArg Sum.inl (Subtype.ext e)
  intro c hc
  let a : labelsAt G f p := ⟨c, subset G x.property hc⟩
  exact ⟨.inl a, mem_inter.mpr ⟨mem_nbr.mpr hc, mem_image_of_mem _ (mem_univ a)⟩, rfl⟩

end PartMinor
end SimpleGraph.Contacts
