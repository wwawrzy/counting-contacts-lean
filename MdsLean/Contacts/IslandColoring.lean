/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.ColoringLink
import MdsLean.Contacts.Linkage

/-!
# Extending a list coloring across an island

The reduction to small islands is the one used by Dvořák and Norin
in *Islands in minor-closed classes. I*. We use the condition only for
induced subgraphs and prove the coloring statement directly.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

open Wagner

variable {V Color : Type} [Fintype V] {G : SimpleGraph V} {t b : ℕ}

/-- An island has fewer than t outside neighbors at each of its vertices. -/
def HasIsland (G : SimpleGraph V) (t b : ℕ) : Prop :=
  ∃ I : Finset V, I.Nonempty ∧ I.card ≤ b ∧ ∀ x ∈ I, (nbr G x \ I).card < t

/-- State the condition for all induced subgraphs using subsets of V,
so that a partial coloring never has to change its vertex type. -/
def Everywhere (G : SimpleGraph V) (t b : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ I : Finset V, I ⊆ S ∧ I.Nonempty ∧ I.card ≤ b ∧
    ∀ x ∈ I, (nbr G x ∩ (S \ I)).card < t

variable {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}

/-- Pull the island in the induced subgraph back to V. -/
theorem everywhere (hF : MinorClosed F)
    (found : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), F W H →
      Nonempty W → HasIsland H t b)
    (hG : F V G) : Everywhere G t b := by
  intro S hs
  let W := (S : Set V)
  letI : DecidableEq (↥W) := fun _ _ => Classical.propDecidable _
  let H := G.induce W
  have hn : Nonempty W := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  have hH : F W H := hF V W G H hG (G.induce_isMinor W)
  obtain ⟨J, hnJ, size, small⟩ := found W H hH hn
  let I := J.image (Subtype.val : W → V)
  have incl : I ⊆ S := by
    intro x h
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact v.property
  refine ⟨I, incl, hnJ.image _, card_image_le.trans size, ?_⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  have sub : nbr G v.val ∩ (S \ I) ⊆ (nbr H v \ J).image (Subtype.val : W → V) := by
    intro y hy
    obtain ⟨hyv, hy⟩ := mem_inter.mp hy
    obtain ⟨hys, hyi⟩ := mem_sdiff.mp hy
    let u : W := ⟨y, hys⟩
    have adj : G.Adj v.val y := mem_nbr.mp hyv
    refine mem_image.mpr ⟨u, mem_sdiff.mpr ⟨mem_nbr.mpr adj, ?_⟩, rfl⟩
    exact fun hu => hyi (mem_image_of_mem _ hu)
  exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) (small v hv)

/-- Color the rest first. At x in the island, fewer than t colors
are forbidden by the already colored neighbors of x. A connected
monochromatic set that meets the island cannot leave it. -/
theorem color_subsets (ht : 1 ≤ t) (islands : Everywhere G t b)
    (lists : V → Finset Color) (big : ∀ v, t ≤ (lists v).card) (S : Finset V) :
    ∃ paint : V → Color, (∀ v, paint v ∈ lists v) ∧
      ∀ X : Finset V, X ⊆ S → (G.induce (X : Set V)).Connected →
        (∀ v ∈ X, ∀ w ∈ X, paint v = paint w) → X.card ≤ b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · have pick (x : V) : (lists x).Nonempty := card_pos.mp (ht.trans (big x))
      refine ⟨fun v => (pick v).choose, fun v => (pick v).choose_spec, ?_⟩
      intro X sub _ _
      exact le_trans (card_le_card sub) (by simp [h])
    obtain ⟨I, sub, nonempty, size, small⟩ := islands S h
    obtain ⟨old, ok, limit⟩ := ih (S \ I) (sdiff_ssubset sub nonempty)
    have choose_new (x) (hx : x ∈ I) :
        ∃ z ∈ lists x, z ∉ (nbr G x ∩ (S \ I)).image old := by
      exact exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt card_image_le ((small x hx).trans_le (big x)))
    let paint (x : V) := if hx : x ∈ I then (choose_new x hx).choose else old x
    have away (x) (hx : x ∉ I) : paint x = old x := dif_neg hx
    refine ⟨paint, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ I
      · rw [show paint x = _ from dif_pos hx]
        exact (choose_new x hx).choose_spec.1
      rw [away x hx]
      exact ok x
    intro X hX conn same
    by_cases hit : ∃ v ∈ X, v ∈ I
    · obtain ⟨v, hv, hi⟩ := hit
      have inside : X ⊆ I := by
        intro w hw
        apply linked_iff.mpr conn.preconnected (· ∈ I) v w hv hw hi
        intro x y hx hy e hxi
        by_contra hyi
        have hxy : y ∈ nbr G x ∩ (S \ I) :=
          mem_inter.mpr ⟨mem_nbr.mpr e, mem_sdiff.mpr ⟨hX hy, hyi⟩⟩
        have eq := same x hx y hy
        rw [show paint x = _ from dif_pos hxi, away y hyi] at eq
        exact (choose_new x hxi).choose_spec.2 (mem_image.mpr ⟨y, hxy, eq.symm⟩)
      exact (card_le_card inside).trans size
    have out (v) (hv : v ∈ X) : v ∉ I := fun hi => hit ⟨v, hv, hi⟩
    apply limit X (fun v hv => mem_sdiff.mpr ⟨hX hv, out v hv⟩) conn
    intro v hv w hw
    rw [← away v (out v hv), ← away w (out w hw)]
    exact same v hv w hw

/-- Uniformly small islands give a uniform clustering bound for lists. -/
theorem color_of_islands (hF : MinorClosed F) (ht : 1 ≤ t)
    (found : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), F V G →
      Nonempty V → HasIsland G t b) : ClusteredLists F t := by
  refine ⟨b, fun V _ G hG Color lists big => ?_⟩
  obtain ⟨paint, ok, limit⟩ := color_subsets ht (everywhere hF found hG) lists big univ
  exact ⟨paint, ok, fun X => limit X (subset_univ _)⟩

end Islands
end SimpleGraph.Contacts
