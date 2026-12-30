/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandColoring

/-!
# Connected regions of a tree decomposition

A region has all its outside neighbors in one bag. A bag with this
property can also meet the region. Deleting it leaves strictly smaller
regions, all guarded by this same bag. The decomposition tree need
not be finite.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

open Wagner

variable {V ι : Type} {G : SimpleGraph V} {T : SimpleGraph ι}
  {R : Finset V} (D : G.TreeDecomposition T)

/-- All neighbors of the region outside it occur in this bag. -/
def Guards (D : G.TreeDecomposition T) (R : Finset V) (i : ι) : Prop :=
  ∀ x ∈ R, ∀ y ∉ R, G.Adj x y → y ∈ D.bag i

/-- A nonempty connected region with a bag containing its boundary. -/
def Region (D : G.TreeDecomposition T) (R : Finset V) : Prop :=
  R.Nonempty ∧ Linked G (R : Set V) ∧ ∃ i, Guards D R i

/-- If the bag at i misses the region, all bags meeting the region
are in the same component of the tree with i removed. First cross
between any two bags containing the same vertex. -/
theorem bag_walk {i a b : ι} {x : V} (hi : x ∉ D.bag i)
    (ha : x ∈ D.bag a) (hb : x ∈ D.bag b) :
    ∃ p : T.Walk a b, i ∉ p.support := by
  obtain ⟨p⟩ := D.isTree.connected.preconnected a b
  exact ⟨p.toPath.val, fun h => hi (D.bag_connected x _ p.toPath.property ha hb h)⟩

/-- Propagate the assertion along edges of the connected region. -/
theorem reach_bags (link : Linked G (R : Set V))
    {i a b : ι} (miss : ∀ x ∈ R, x ∉ D.bag i)
    {x y : V} (hx : x ∈ R) (ha : x ∈ D.bag a) (hy : y ∈ R) (hb : y ∈ D.bag b) :
    ∃ p : T.Walk a b, i ∉ p.support := by
  let P (v : V) := ∀ j, v ∈ D.bag j → ∃ p : T.Walk a j, i ∉ p.support
  have start : P x := fun _ h => bag_walk D (miss x hx) ha h
  have step (u v) (_ : u ∈ (R : Set V)) (hv : v ∈ (R : Set V)) (e : G.Adj u v)
      (pu : P u) : P v := by
    intro j hj
    obtain ⟨k, uk, vk⟩ := D.edge_mem e
    obtain ⟨p, hp⟩ := pu k uk
    obtain ⟨q, hq⟩ := bag_walk D (miss v hv) vk hj
    exact ⟨p.append q, fun h => ((p.mem_support_append_iff q).mp h).elim hp hq⟩
  exact link P x y hx hy start step b hb

/-- Move from a guarding bag towards any bag meeting the region.
Up to and including the first meeting, no boundary vertex is lost. -/
theorem first_bag (link : Linked G (R : Set V))
    {i z : ι} {x : V} (hx : x ∈ R) (hz : x ∈ D.bag z)
    (p : T.Walk i z) (hp : p.IsPath) (guarded : Guards D R i) :
    ∃ j, Guards D R j ∧ ∃ v ∈ R, v ∈ D.bag j := by
  induction p with
  | nil => exact ⟨_, guarded, x, hx, hz⟩
  | @cons i j z e p ih =>
    by_cases hit : ∃ v ∈ R, v ∈ D.bag i
    · exact ⟨i, guarded, hit⟩
    push Not at hit
    obtain ⟨hp', hi⟩ := (Walk.cons_isPath_iff e p).mp hp
    apply ih hz hp'
    intro v hv u hu adj
    obtain ⟨k, vk, uk⟩ := D.edge_mem adj
    obtain ⟨q, hq⟩ := reach_bags D link hit hx hz hv vk
    let r := p.append q
    have hr : i ∉ r.support := fun h => ((p.mem_support_append_iff q).mp h).elim hi hq
    have path : (Walk.cons e r.toPath.val).IsPath :=
      r.toPath.property.cons (fun h => hr (r.support_toPath_subset h))
    have hj : j ∈ (Walk.cons e r.toPath.val).support := by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    exact D.bag_connected u _ path (guarded v hv u hu adj) uk hj

/-- A guarding bag can be chosen so that removing it makes progress. -/
theorem split_bag (h : Region D R) : ∃ j, Guards D R j ∧ ∃ v ∈ R, v ∈ D.bag j := by
  obtain ⟨⟨x, hx⟩, link, i, guardI⟩ := h
  obtain ⟨z, hz⟩ := D.cover x
  obtain ⟨p⟩ := D.isTree.connected.preconnected i z
  exact first_bag D link hx hz p.toPath.val p.toPath.property guardI

open Wagner

variable {V ι : Type} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph ι}
  {D : G.TreeDecomposition T} {R S : Finset V} {x y : V}

/-- The vertex set of a component of the graph induced on S. -/
def piece (G : SimpleGraph V) (S : Finset V) (x : V) :=
  (region G (S : Set V) x).toFinset

@[simp] theorem mem_piece : y ∈ piece G S x ↔ y ∈ region G (S : Set V) x :=
  Set.mem_toFinset

theorem in_piece : x ∈ piece G S x := mem_piece.mpr origin

theorem piece_sub (hx : x ∈ S) : piece G S x ⊆ S :=
  fun _ h => region_sub (mem_coe.mpr hx) (mem_piece.mp h)

theorem piece_link (hx : x ∈ S) : Linked G (piece G S x : Set V) := by
  rw [piece, Set.coe_toFinset]
  exact region_linked (mem_coe.mpr hx)

theorem piece_step (hx : x ∈ S) (hy : y ∈ piece G S x) {z : V}
    (hz : z ∈ S) (e : G.Adj y z) : z ∈ piece G S x :=
  mem_piece.mpr (region_step (mem_coe.mpr hx) (mem_piece.mp hy) hz e)

theorem piece_symm (hx : x ∈ S) (hy : y ∈ piece G S x) : x ∈ piece G S y := by
  have sub : piece G S x ⊆ S := piece_sub hx
  exact piece_link hx (· ∈ piece G S y) y x hy in_piece in_piece
    fun _ _ _ hv e h => piece_step (sub hy) h (sub hv) e

/-- After deleting a guarding bag, any edge leaving one of the
remaining components has its other end in the deleted bag. -/
theorem piece_guard {i : ι} (guardI : Guards D R i)
    (hx : x ∈ R \ (D.bag i).toFinset) :
    Guards D (piece G (R \ (D.bag i).toFinset) x) i := by
  intro u hu v hv e
  have h := mem_sdiff.mp (piece_sub hx hu)
  by_cases outside : v ∈ R
  · by_contra miss
    exact hv (piece_step hx hu (mem_sdiff.mpr ⟨outside, fun k => miss (Set.mem_toFinset.mp k)⟩) e)
  exact guardI u h.1 v outside e

/-- In a nonempty graph with no small island, every component
is large and has empty boundary. -/
theorem start_region {t b : ℕ} (D : G.TreeDecomposition T) (x : V)
    (none : ¬ HasIsland G t b) (ht : 1 ≤ t) :
    ∃ R, Region D R ∧ b < R.card := by
  let R := piece G univ x
  have hx : x ∈ R := in_piece
  have closed (u) (hu : u ∈ R) (v) (e : G.Adj u v) : v ∈ R :=
    piece_step (mem_univ _) hu (mem_univ _) e
  obtain ⟨i⟩ := D.isTree.connected.nonempty
  have guardI : Guards D R i := fun a ha c hc e => (hc (closed a ha c e)).elim
  refine ⟨R, ⟨⟨x, hx⟩, piece_link (mem_univ _), i, guardI⟩, ?_⟩
  by_contra! h
  refine none ⟨R, ⟨x, hx⟩, h, fun u hu => ?_⟩
  have sub : nbr G u ⊆ R := fun v hv => closed u hu v (mem_nbr.mp hv)
  rwa [sdiff_eq_empty_iff_subset.mpr sub, card_empty, Nat.lt_iff_add_one_le, Nat.zero_add]

end Islands
end SimpleGraph.Contacts
