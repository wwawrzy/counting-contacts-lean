/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.WheelStrip
import MdsLean.Contacts.WheelRims

/-!
# The two cycles around a wheel

The neighbors of c are the rim. The neighbors of z form the surrounding
cycle. Every vertex of one cycle sees two vertices of the other cycle.
We verify this through the subdivisions and then identify the cycles in
the rotation system.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V : Type} [Fintype V] {T : SimpleGraph V} {a b u v c z : V}

/-- Every neighbor of c has two different neighbors on the other cycle. -/
def AcrossRim (T : SimpleGraph V) (c z : V) : Prop :=
  ∀ i, T.Adj c i → ∃ j k, j ≠ k ∧ T.Adj z j ∧ T.Adj z k ∧ T.Adj i j ∧ T.Adj i k

structure WheelLayers (T : SimpleGraph V) (c z : V) : Prop where
  apart : ¬ T.Adj c z
  disjoint : ∀ i, T.Adj c i → ¬ T.Adj z i
  inner : AcrossRim T c z
  outer : AcrossRim T z c

namespace WheelLayers

omit [Fintype V] in
theorem swap (L : WheelLayers T c z) : WheelLayers T z c :=
  ⟨fun h => L.apart h.symm, fun i h e => L.disjoint i e h, L.outer, L.inner⟩

/-- All vertices other than the two centers are on one of the cycles. -/
theorem cover {n : ℕ} (L : WheelLayers T c z) (ne : c ≠ z) (order : Fintype.card V = 2 * n + 2)
    (left : (nbr T c).card = n) (right : (nbr T z).card = n)
    (i : V) (hc : i ≠ c) (hz : i ≠ z) : T.Adj c i ∨ T.Adj z i := by
  have dis : Disjoint (nbr T c) (nbr T z) :=
    Finset.disjoint_left.mpr fun x hx hy => L.disjoint x (mem_nbr.mp hx) (mem_nbr.mp hy)
  have total : insert c (insert z (nbr T c ∪ nbr T z)) = univ := by
    refine eq_univ_of_card _ ?_
    have h := L.apart
    have h' : ¬ T.Adj z c := fun he => h he.symm
    rw [card_insert_of_notMem (by simp [ne, h']), card_insert_of_notMem (by simp [h]),
      card_union_of_disjoint dis, left, right, order]
    omega
  have mem : i ∈ insert c (insert z (nbr T c ∪ nbr T z)) := total.symm ▸ mem_univ i
  simpa only [mem_insert, hc, hz, false_or, mem_union, mem_nbr] using mem

/-- Each vertex has five neighbors. Besides c and two vertices on
the other cycle, it sees just the predecessor and successor on this rim. -/
theorem rim (L : WheelLayers T c z) (S : Sphere T) (hn : 4 ≤ Fintype.card V)
    (five : ∀ i, T.Adj c i → (nbr T i).card = 5) : Puncture.Clean S c := by
  apply S.rim_of_budget hn
  intro i hi
  obtain ⟨j, k, ne, hj, hk, ij, ik⟩ := L.inner i hi
  have out : ¬ T.Adj z c := fun h => L.apart h.symm
  have cj : c ≠ j := fun e => out (e.symm ▸ hj)
  have ck : c ≠ k := fun e => out (e.symm ▸ hk)
  refine ⟨{c,j,k}, insert_subset (mem_nbr.mpr hi.symm) (insert_subset (mem_nbr.mpr ij)
    (singleton_subset_iff.mpr (mem_nbr.mpr ik))), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx h
    have adj := mem_nbr.mp h
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with e | e | e
    · exact adj.ne e.symm
    · exact L.disjoint j (e ▸ adj) hj
    exact L.disjoint k (e ▸ adj) hk
  rw [card_insert_of_notMem (by simp [cj, ck]), card_pair ne, five i hi]

end WheelLayers

namespace WheelStrip

variable (P : WheelStrip T a b u v c z)

/-- The only old edges removed in one extension are the subdivided
edges ab and uv and the exchanged edge bu. -/
theorem old_adj (i j : V) : P.exchange.graph.Adj (old i) (old j) ↔
    T.Adj i j ∧ ¬ Flip.cut a b i j ∧ ¬ Flip.cut u v i j ∧ ¬ Flip.cut b u i j := by
  change (P.outer.graph.Adj (old i) (old j) ∧ ¬ Flip.cut (old b) (old u) (old i) (old j)) ∨
    Flip.cut P.exchange.a P.exchange.b (old i) (old j) ↔ _
  rw [P.newRim, P.newOuter]
  simp [old, P.outer.old, P.inner.old, Flip.cut, and_assoc]

/-- The new rim vertex sees a,b,c,u and the new outer vertex. -/
theorem rim_adj (i : V) : P.exchange.graph.Adj (some none) (old i) ↔
    i = a ∨ i = b ∨ i = u ∨ i = c := by
  change (P.outer.graph.Adj (some none) (old i) ∧ ¬ Flip.cut (old b) (old u) (some none) (old i)) ∨
    Flip.cut P.exchange.a P.exchange.b (some none) (old i) ↔ _
  rw [P.newRim, P.newOuter]
  simp [old, P.outer.old, P.inner.new_edge, P.inner.mem, P.leftA, P.leftB, Flip.cut]

/-- The new outer vertex sees u,v,z,b and the new rim vertex. -/
theorem outer_adj (i : V) : P.exchange.graph.Adj none (old i) ↔
    i = u ∨ i = v ∨ i = z ∨ i = b := by
  change (P.outer.graph.Adj none (old i) ∧ ¬ Flip.cut (old b) (old u) none (old i)) ∨
    Flip.cut P.exchange.a P.exchange.b none (old i) ↔ _
  rw [P.newRim, P.newOuter]
  simp [old, P.outer.new_edge, P.outer.mem, P.rightA, P.rightB, Flip.cut]

theorem fresh_edge : P.exchange.graph.Adj (some none) none := by
  rw [← P.newRim, ← P.newOuter]
  exact .inr (.inl ⟨rfl, rfl⟩)

theorem old_centers (i : V) :
    (P.exchange.graph.Adj (old c) (old i) ↔ T.Adj c i) ∧
    (P.exchange.graph.Adj (old z) (old i) ↔ T.Adj z i) := by
  have h := P.distinct
  simp at h
  rw [P.old_adj, P.old_adj]
  unfold Flip.cut
  grind

include P in
theorem spokes : T.Adj c a ∧ T.Adj c b ∧ T.Adj z u ∧ T.Adj z v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← P.inward]
    exact (P.S.second P.ab.symm).symm
  · rw [← P.inward]
    exact (P.S.first P.ab.symm).symm
  · rw [← P.outward]
    exact (P.S.first P.uv).symm
  · rw [← P.outward]
    exact (P.S.second P.uv).symm

/-- Only the cross-edge bu moves. This lets us transport the two
neighbors on the opposite cycle injectively. -/
theorem stay (L : WheelLayers T c z) {i j : V} (hi : T.Adj c i) (hj : T.Adj z j)
    (edge : T.Adj i j) (keep : ¬ (i = b ∧ j = u)) : P.exchange.graph.Adj (old i) (old j) := by
  obtain ⟨ca, cb, zu, zv⟩ := P.spokes
  have hb : j ≠ b := fun e => L.disjoint b cb (e ▸ hj)
  have ha : j ≠ a := fun e => L.disjoint a ca (e ▸ hj)
  have hu : i ≠ u := fun e => L.disjoint u (e ▸ hi) zu
  have hv : i ≠ v := fun e => L.disjoint v (e ▸ hi) zv
  rw [P.old_adj]
  unfold Flip.cut
  tauto

theorem extend_layers (L : WheelLayers T c z) :
    WheelLayers P.exchange.graph (old c) (old z) := by
  have h := P.distinct
  simp at h
  obtain ⟨ca, cb, zu, zv⟩ := P.spokes
  have hubR : P.exchange.graph.Adj (old c) (some none) :=
    ((P.rim_adj c).mpr (.inr (.inr (.inr rfl)))).symm
  have hubO : P.exchange.graph.Adj (old z) none :=
    ((P.outer_adj z).mpr (.inr (.inr (.inl rfl)))).symm
  have notR : ¬ P.exchange.graph.Adj (old c) none := by
    rw [adj_comm, P.outer_adj]
    grind
  have notO : ¬ P.exchange.graph.Adj (old z) (some none) := by
    rw [adj_comm, P.rim_adj]
    grind
  refine ⟨fun e => L.apart ((P.old_centers _).1.mp e), ?_, ?_, ?_⟩
  · rintro (_ | (_ | i)) hi hj
    · exact notR hi
    · exact notO hj
    exact L.disjoint i ((P.old_centers i).1.mp hi) ((P.old_centers i).2.mp hj)
  · rintro (_ | (_ | i)) hi
    · exact (notR hi).elim
    · exact ⟨none, old u, by simp [old], hubO, (P.old_centers u).2.mpr zu,
        P.fresh_edge, (P.rim_adj u).mpr (.inr (.inr (.inl rfl)))⟩
    have hc := (P.old_centers i).1.mp hi
    let move := fun j => if i = b ∧ j = u then none else old j
    have inj : Function.Injective move := by
      intro j k e
      unfold move old at e
      split_ifs at e <;> simp_all only [Option.some.injEq]
    have pair (j : V) (hj : T.Adj z j) (e : T.Adj i j) :
        P.exchange.graph.Adj (old z) (move j) ∧ P.exchange.graph.Adj (old i) (move j) := by
      unfold move
      split
      next eq =>
        rw [eq.1]
        exact ⟨hubO, ((P.outer_adj b).mpr (.inr (.inr (.inr rfl)))).symm⟩
      next miss => exact ⟨(P.old_centers j).2.mpr hj, P.stay L hc hj e miss⟩
    obtain ⟨j, k, ne, hj, hk, ij, ik⟩ := L.inner i hc
    exact ⟨move j, move k, inj.ne ne, (pair j hj ij).1, (pair k hk ik).1,
      (pair j hj ij).2, (pair k hk ik).2⟩
  rintro (_ | (_ | i)) hi
  · exact ⟨some none, old b, by simp [old], hubR, (P.old_centers b).1.mpr cb,
      P.fresh_edge.symm, (P.outer_adj b).mpr (.inr (.inr (.inr rfl)))⟩
  · exact (notO hi).elim
  have hz := (P.old_centers i).2.mp hi
  let move := fun j => if j = b ∧ i = u then some none else old j
  have inj : Function.Injective move := by
    intro j k e
    unfold move old at e
    split_ifs at e <;> simp_all only [Option.some.injEq, reduceCtorEq]
  have pair (j : V) (hj : T.Adj c j) (e : T.Adj i j) :
      P.exchange.graph.Adj (old c) (move j) ∧ P.exchange.graph.Adj (old i) (move j) := by
    unfold move
    split
    next eq =>
      rw [eq.2]
      exact ⟨hubR, ((P.rim_adj u).mpr (.inr (.inr (.inl rfl)))).symm⟩
    next miss => exact ⟨(P.old_centers j).1.mpr hj, (P.stay L hj hz e.symm miss).symm⟩
  obtain ⟨j, k, ne, hj, hk, ij, ik⟩ := L.outer i hz
  exact ⟨move j, move k, inj.ne ne, (pair j hj ij).1, (pair k hk ik).1,
    (pair j hj ij).2, (pair k hk ik).2⟩

/-- The two pentagons of the icosahedron have these incidences. -/
theorem initial_layers : WheelLayers Layers.valid12.graph 0 11 := by
  constructor
  · change (11 : Fin 12) ∉ Layers.layers12 0
    decide
  · change ∀ i, i ∈ Layers.layers12 0 → i ∉ Layers.layers12 11
    decide +kernel
  · change ∀ i, i ∈ Layers.layers12 0 → ∃ j k, j ≠ k ∧ j ∈ Layers.layers12 11 ∧
      k ∈ Layers.layers12 11 ∧ j ∈ Layers.layers12 i ∧ k ∈ Layers.layers12 i
    decide +kernel
  · change ∀ i, i ∈ Layers.layers12 11 → ∃ j k, j ≠ k ∧ j ∈ Layers.layers12 0 ∧
      k ∈ Layers.layers12 0 ∧ j ∈ Layers.layers12 i ∧ k ∈ Layers.layers12 i
    decide +kernel

/-- One surrounded wheel on a rim of any length n ≥ 5. -/
theorem layers {n : ℕ} (hn : 5 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a b u v c z : V),
      Nonempty (WheelStrip G a b u v c z) ∧ WheelLayers G c z ∧ Fintype.card V = 2 * n + 2 ∧
        ∀ i, (nbr G i).card = if i = c ∨ i = z then n else 5 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨Fin 12, inferInstance, _, 1, 2, 7, 8, 0, 11, ⟨initial⟩, initial_layers, Fintype.card_fin _, ?_⟩
    intro i
    rw [Layers.valid12.degree, ite_self]
    exact (by decide : ∀ i, (Layers.layers12 i).length = 5) i
  | succ n _ ih =>
    obtain ⟨V, _, G, a, b, u, v, c, z, ⟨P⟩, L, size, degree⟩ := ih
    refine ⟨Option (Option V), inferInstance, _, _, _, _, _, _, _, ⟨P.extend⟩, P.extend_layers L, ?_, ?_⟩
    · rw [Fintype.card_option, Fintype.card_option, size]
      omega
    rintro (_ | (_ | i))
    · simp [old, P.new_degrees.2]
    · simp [old, P.new_degrees.1]
    rw [P.old_degree, degree]
    simp only [old, Option.some.injEq]
    split <;> omega


end WheelStrip
end SimpleGraph.Contacts
