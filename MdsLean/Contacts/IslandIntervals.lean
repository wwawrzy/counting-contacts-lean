/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandMenger

/-!
# Contracting the intervals between marked vertices

A path meeting m marked vertices gives m disjoint connected branch
sets in path order. Each set contains its designated mark. We keep
all the vertices up to the position before the next mark, so the
consecutive branch sets are adjacent.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

open Wagner

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

namespace Track

variable (P : Track G)

/-- Vertices of an initial part of a path starting at position a.
The predicate Q will stop it just before the next selected mark. -/
def segment (a : ℕ) (Q : ℕ → Prop) : Set V :=
  {v | ∃ d : ℕ, a ≤ d ∧ d ≤ P.walk.length ∧ Q d ∧ P.walk.getVert d = v}

theorem segment_connected {a : ℕ} {Q : ℕ → Prop} (ha : a ≤ P.walk.length) (qa : Q a)
    (down : ∀ i j, i ≤ j → Q j → Q i) : (G.induce (P.segment a Q)).Connected := by
  let S := P.segment a Q
  have start : P.walk.getVert a ∈ S := ⟨a, le_rfl, ha, qa, rfl⟩
  have grow (R : V → Prop) (h0 : R (P.walk.getVert a))
      (step : ∀ x y, x ∈ S → y ∈ S → G.Adj x y → R x → R y) :
      ∀ v ∈ S, R v := by
    rintro _ ⟨d, ad, endD, hd, rfl⟩
    induction d, ad using Nat.le_induction with
    | base => exact h0
    | succ i ai ih =>
      have hi := down i (i + 1) (Nat.le_succ _) hd
      have inside : P.walk.getVert i ∈ S := ⟨i, ai, by omega, hi, rfl⟩
      have next : P.walk.getVert (i + 1) ∈ S := ⟨_, by omega, endD, hd, rfl⟩
      exact step _ _ inside next (P.walk.adj_getVert_succ (by omega)) (ih (by omega) hi)
  have link : Linked G S := by
    intro R x y hx hy rx step
    refine grow R ?_ step y hy
    by_contra miss
    exact grow (fun v => ¬ R v) miss
      (fun u v hu hv e hu' hv' => hu' (step v u hv hu e.symm hv')) x hx rx
  exact link.bag start

theorem connected : (G.induce P.vertices).Connected := by
  have h : P.vertices = P.segment 0 (fun _ => True) := by
    ext x
    change x ∈ P.walk.support ↔ ∃ d : ℕ, 0 ≤ d ∧ d ≤ P.walk.length ∧ True ∧ P.walk.getVert d = x
    rw [Walk.mem_support_iff_exists_getVert]
    exact ⟨fun ⟨d, e, h⟩ => ⟨d, Nat.zero_le _, h, trivial, e⟩, fun ⟨d, _, h, _, e⟩ => ⟨d, e, h⟩⟩
  rw [h]
  exact P.segment_connected (Nat.zero_le _) trivial (by simp)

theorem nonempty : P.vertices.Nonempty := ⟨P.src, P.walk.start_mem_support⟩

/-- Order m marked vertices by their positions along the path. -/
theorem ordered_marks {S : Finset V} (sub : (S : Set V) ⊆ P.vertices)
    (size : m ≤ S.card) :
    ∃ a : Fin m → ℕ, StrictMono a ∧ ∀ i, a i ≤ P.walk.length ∧ P.walk.getVert (a i) ∈ S := by
  let U := (range (P.walk.length + 1)).filter fun i => P.walk.getVert i ∈ S
  have cover : S ⊆ U.image P.walk.getVert := by
    intro x hx
    obtain ⟨i, hi, h⟩ := Walk.mem_support_iff_exists_getVert.mp (sub hx : x ∈ P.walk.support)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr h), hi.symm ▸ hx⟩, hi⟩
  obtain ⟨T, inU, cardT⟩ := exists_subset_card_eq
    (size.trans ((card_le_card cover).trans card_image_le))
  refine ⟨T.orderEmbOfFin cardT, (T.orderEmbOfFin cardT).strictMono, ?_⟩
  intro i
  obtain ⟨hi, mark⟩ := mem_filter.mp (inU (T.orderEmbOfFin_mem cardT i))
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hi), mark⟩

/-- Contract the segment beginning at one mark and ending immediately
before the next one. Include the tail of the path in the last segment. -/
def part (a : Fin m → ℕ) (i : Fin m) :=
  P.segment (a i) fun d => ∀ j, i < j → d < a j

theorem part_sub (a : Fin m → ℕ) (i : Fin m) : P.part a i ⊆ P.vertices := by
  rintro _ ⟨d, _, _, _, rfl⟩
  exact P.walk.getVert_mem_support d

variable {a : Fin m → ℕ}

theorem part_start (mono : StrictMono a) (length : ∀ i, a i ≤ P.walk.length) (i : Fin m) :
    P.walk.getVert (a i) ∈ P.part a i :=
  ⟨a i, le_rfl, length i, fun _ h => mono h, rfl⟩

theorem part_connected (mono : StrictMono a) (length : ∀ i, a i ≤ P.walk.length) (i : Fin m) :
    (G.induce (P.part a i)).Connected :=
  P.segment_connected (length i) (fun _ h => mono h) fun _ _ h ok j hj => h.trans_lt (ok j hj)

theorem part_disjoint (a : Fin m → ℕ) (i j : Fin m) (h : i ≠ j) :
    Disjoint (P.part a i) (P.part a j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨d, hd, endD, beforeD, rfl⟩ ⟨e, he, endE, beforeE, eq⟩
  have de : e = d := P.path.getVert_injOn endE endD eq
  rcases h.lt_or_gt with lt | gt
  · have := beforeD j lt
    omega
  have := beforeE i gt
  omega

theorem next_part (mono : StrictMono a) (length : ∀ i, a i ≤ P.walk.length)
    (i j : Fin m) (h : i.val + 1 = j.val) :
    ∃ x ∈ P.part a i, ∃ y ∈ P.part a j, G.Adj x y := by
  have lt : a i < a j := mono (by omega)
  have len := length j
  have last : P.walk.getVert (a j - 1) ∈ P.part a i := by
    refine ⟨a j - 1, by omega, by omega, ?_, rfl⟩
    intro r hr
    have := mono.monotone (show j ≤ r by omega)
    omega
  refine ⟨_, last, _, P.part_start mono length j, ?_⟩
  have e := P.walk.adj_getVert_succ (i := a j - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ a j)] at e

theorem part_adjacent (mono : StrictMono a) (length : ∀ i, a i ≤ P.walk.length)
    (i j : Fin m) (e : (pathGraph m).Adj i j) :
    ∃ x ∈ P.part a i, ∃ y ∈ P.part a j, G.Adj x y := by
  rcases pathGraph_adj.mp e with h | h
  · exact P.next_part mono length i j h
  obtain ⟨y, hy, x, hx, ex⟩ := P.next_part mono length j i h
  exact ⟨x, hx, y, hy, ex.symm⟩

end Track

end Islands
end SimpleGraph.Contacts
