/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Identify

/-!
# Graphs obtained by gluing triangulated disks

An edge of the resulting graph comes from one of the two disks.
Off the common boundary the full neighbourhood survives. On the boundary
the only repeated neighbours are the two adjacent boundary vertices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W Z : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}
  {A : Disk T} {B : Disk U} {f : V → Z} {g : W → Z} {i j : V} {u v : W} {s t : Z} {G : SimpleGraph Z}

/-- The indicated union graph on a glued vertex set. -/
structure Sewn (A : Disk T) (B : Disk U) (f : V → Z) (g : W → Z) (G : SimpleGraph Z) : Prop where
  seam : Seam A B f g
  adj : ∀ {s t}, G.Adj s t ↔ (∃ i j, f i = s ∧ f j = t ∧ T.Adj i j) ∨
    (∃ u v, g u = s ∧ g v = t ∧ U.Adj u v)

theorem Seam.paste (H : Seam A B f g) : Sewn A B f g (shrink T f ⊔ shrink U g) where
  seam := H
  adj := by
    intro s t
    constructor
    · rintro (h|h)
      · exact .inl h.2
      · exact .inr h.2
    · rintro (⟨i,j,rfl,rfl,he⟩|⟨u,v,rfl,rfl,he⟩)
      · exact .inl ⟨H.left.ne he.ne,i,j,rfl,rfl,he⟩
      · exact .inr ⟨H.right.ne he.ne,u,v,rfl,rfl,he⟩

namespace Sewn

variable (H : Sewn A B f g G)
include H

theorem swap : Sewn B A g f G := ⟨H.seam.swap,H.adj.trans or_comm⟩

theorem edge (h : T.Adj i j) : G.Adj (f i) (f j) :=
  H.adj.mpr (.inl ⟨_,_,rfl,rfl,h⟩)

theorem induced : G.Adj (f i) (f j) ↔ T.Adj i j := by
  refine ⟨fun h => ?_,H.edge⟩
  rcases H.adj.mp h with ⟨a,b,ha,hb,he⟩|⟨u,v,hu,hv,he⟩
  · rwa [← H.seam.left ha,← H.seam.left hb]
  · exact (H.seam.swap.opposite hu hv he).1

theorem connected : G.Preconnected := by
  obtain ⟨a,ha⟩ := A.nonempty
  obtain ⟨b,hb⟩ := (H.seam.domain a).mp ha
  have path (s : Z) : G.Reachable (f a) s := by
    rcases H.seam.cover s with ⟨i,rfl⟩|⟨u,rfl⟩
    · exact (A.connected a i).map (⟨f,fun {_ _} he => H.edge he⟩ : T →g G)
    · rw [hb]
      exact (B.connected b u).map (⟨g,fun {_ _} he => H.swap.edge he⟩ : U →g G)
  exact fun s t => (path s).symm.trans (path t)

variable [Fintype Z]

theorem off (hi : i ∉ A.rim) : nbr G (f i) = (nbr T i).image f := by
  ext s
  rw [mem_nbr,mem_image]
  constructor
  · intro hs
    rcases H.adj.mp hs with ⟨a,b,ha,hb,he⟩|⟨u,v,hu,hv,he⟩
    · exact ⟨b,mem_nbr.mpr (H.seam.left ha ▸ he),hb⟩
    · exact (hi (H.seam.on_left hu.symm)).elim
  · rintro ⟨j,hj,rfl⟩
    exact H.edge (mem_nbr.mp hj)

theorem off_degree (hi : i ∉ A.rim) : (nbr G (f i)).card = (nbr T i).card := by
  rw [H.off hi,card_image_of_injective _ H.seam.left]

theorem on (hi : f i = g u) :
    nbr G (f i) = (nbr T i).image f ∪ (nbr U u).image g := by
  ext s
  rw [mem_nbr,mem_union,mem_image,mem_image]
  constructor
  · intro hs
    rcases H.adj.mp hs with ⟨a,b,ha,hb,he⟩|⟨a,b,ha,hb,he⟩
    · exact .inl ⟨b,mem_nbr.mpr (H.seam.left ha ▸ he),hb⟩
    · exact .inr ⟨b,mem_nbr.mpr (H.seam.right (ha.trans hi) ▸ he),hb⟩
  · rintro (⟨j,hj,rfl⟩|⟨v,hv,rfl⟩)
    · exact H.edge (mem_nbr.mp hj)
    · rw [hi]; exact H.swap.edge (mem_nbr.mp hv)

omit [Fintype Z] in
theorem repeated (hi : f i = g u) :
    (nbr T i).image f ∩ (nbr U u).image g = {f (A.fw i),f (A.bw i)} := by
  have ha := H.seam.on_left hi
  have hb := H.seam.on_right hi
  ext s
  rw [mem_inter,mem_insert,mem_singleton,mem_image,mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,v,hv,he⟩
    exact (A.chordless ha (H.seam.on_left he.symm) (mem_nbr.mp hj)).imp
      (congrArg f) (congrArg f)
  · rintro (rfl|rfl)
    · exact ⟨⟨_,mem_nbr.mpr (A.fw_adj ha),rfl⟩,
        _,mem_nbr.mpr (B.bw_adj hb),(H.seam.turn hi).symm⟩
    · exact ⟨⟨_,mem_nbr.mpr (A.bw_adj ha),rfl⟩,
        _,mem_nbr.mpr (B.fw_adj hb),(H.seam.back hi).symm⟩

theorem on_degree (hi : f i = g u) :
    (nbr G (f i)).card + 2 = (nbr T i).card + (nbr U u).card := by
  have hh := card_union_add_card_inter ((nbr T i).image f) ((nbr U u).image g)
  rw [← H.on hi,H.repeated hi,card_pair (H.seam.left.ne (A.diff (H.seam.on_left hi))),
    card_image_of_injective _ H.seam.left,card_image_of_injective _ H.seam.right] at hh
  exact hh

end Sewn

end SimpleGraph.Contacts
