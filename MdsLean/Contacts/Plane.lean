/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Quotient
import MdsLean.Contacts.Upper

/-!
# Bounds on a graph given by one planar embedding

The combinatorial input is a spanning subgraph of a coherently oriented
sphere triangulation. Graphs of order at most two require no certificate.
All the intermediate drawings in the proofs are derived from this one input.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {G T : SimpleGraph V} {f : V → C}

/-- Planarity in the spanning triangulation representation. -/
def Plane (G : SimpleGraph V) : Prop := 3 ≤ Fintype.card V → Fill G

theorem Sphere.plane (S : Sphere T) : Plane T := fun _ => ⟨_, le_rfl, ⟨S⟩⟩

theorem Plane.mono (h : Plane T) (hg : G ≤ T) : Plane G := fun hn => (h hn).mono hg

theorem Plane.induced (h : Plane G) (A : Finset V) : Plane (G.induce (A : Set V)) := by
  intro ha
  have ha' : 3 ≤ A.card := by simpa using ha
  obtain ⟨T, ht, ⟨S⟩⟩ := h (ha'.trans (card_le_univ A))
  exact (S.induced _ ha').mono (fun _ _ he => ht he)

variable [Fintype C]

theorem Plane.quotient (h : Plane G) (P : Parts G f) : Plane (shrink G f) := by
  intro hc
  obtain ⟨T, ht, ⟨S⟩⟩ := h (hc.trans (Fintype.card_le_of_surjective f P.onto))
  exact (S.quotient (P.more ht) hc).mono (shrink_mono ht f)

end SimpleGraph.Contacts
