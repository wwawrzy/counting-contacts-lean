/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ContractLift
import MdsLean.Contacts.ExposeRim

/-!
# The 3-connected case of the excluded-minor criterion
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

universe l

variable {V W : Type l} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

open EdgeContraction

/-- Induction hypothesis for graphs on arbitrary smaller finite vertex types. -/
def Smaller (n : ℕ) : Prop :=
  ∀ (I : Type l) [Fintype I] (H : SimpleGraph I),
    Fintype.card I < n → H.IsPlanar → Plane H

omit [Fintype V] [Fintype W] in
theorem planar_minor (h : G.IsPlanar) (hm : U.IsMinor G) : U.IsPlanar :=
  ⟨IsHMinorFree.minor h.1 hm,IsHMinorFree.minor h.2 hm⟩

theorem robust_iff [DecidableEq V] [DecidableRel G.Adj] (hn : k < Fintype.card V) :
    Robust G k ↔ G.IsVertexConnected k := by
  have eq (S : Finset V) : ((↑(univ \ S)) : Set V) = {i | i ∉ S} := by ext; simp
  constructor
  · intro h
    refine ⟨hn,fun S hs => ?_⟩
    have hc := card_sdiff_of_subset (subset_univ S)
    rw [card_univ] at hc
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ \ S).card by omega)
    have hpre := linked_iff.mp (h S hs)
    rw [← eq S] at hpre
    exact { preconnected := hpre, nonempty := ⟨⟨x,hx⟩⟩ }
  · intro h S hs
    rw [← eq S,linked_iff]
    exact (h.2 S hs).preconnected

theorem by_contraction (hn : 5 ≤ Fintype.card V) (hp : G.IsPlanar)
    (ih : Smaller.{l} (Fintype.card V)) (hg : Robust G 3) : Plane G := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc : G.IsKConnected 3 :=
    le_vertexConnectivity_of_isVertexConnected G ((robust_iff (by omega)).mp hg)
  have h4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
    rintro ⟨f⟩
    have he := Fintype.card_congr f.toEquiv
    rw [Fintype.card_fin] at he
    omega
  obtain ⟨u,v,he,ht⟩ := EdgeContraction.IsKConnected.three_exists_contractible_edge G hc h4
  have hsize := contrVertex_card_eq he.ne
  haveI : Nontrivial (ContrVertex u v) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsmall := ih _ _ (by rw [hsize]; omega) (planar_minor hp (contrGraph_isMinor_of_adj G he))
  have hr : Robust (contrGraph G u v) 3 :=
    (robust_iff (by omega)).mpr (SimpleGraph.IsKConnected.isVertexConnected _ ht)
  obtain ⟨e,eu,A⟩ := lift_edge he
  refine expand A hp hsmall hr (by omega) ?_ ?_
  · rw [eu,card_nbr]; exact isKConnected_le_degree G hc u
  · rw [card_nbr]; exact isKConnected_le_degree G hc v

end Wagner

end SimpleGraph.Contacts
