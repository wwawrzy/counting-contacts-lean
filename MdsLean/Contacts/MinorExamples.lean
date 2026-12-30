/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ClosedClasses

/-!
# The complete minors of Corollary 4.4

Write t = s + 3. In both joins, contract s + 1 disjoint edges and keep
the two ends of one more edge. In the converse direction, two branch sets
of any putative complete minor miss the first side.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {s n : ℕ}

/-- K_{s+3} is a minor of K_{s+2,s+2}. We contract s + 1 disjoint edges. -/
theorem complete_in_bipartite (s : ℕ) :
    (completeGraph (Fin (s + 3))).IsMinor
      (completeBipartiteGraph (Fin (s + 2)) (Fin (s + 2))) := by
  let f : Fin (s + 2) ⊕ Fin (s + 2) → Fin (s + 3)
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨if i.val < s + 1 then i.val else s + 2, by split <;> omega⟩
  have P : Parts (completeBipartiteGraph (Fin (s + 2)) (Fin (s + 2))) f := by
    refine parts_of_propagate ?_ ?_
    · intro c
      by_cases hc : c.val < s + 2
      · exact ⟨.inl ⟨c.val, hc⟩, rfl⟩
      · refine ⟨.inr ⟨s + 1, by omega⟩, Fin.ext ?_⟩
        have := c.isLt
        simp only [f, lt_irrefl, if_false]
        omega
    · rintro p (i | i) (j | j) h hp step
      · have h1 : (f (.inl i)).val = (f (.inl j)).val := congrArg _ h
        exact (Fin.ext h1 : i = j) ▸ hp
      · exact step (.inl i) (.inr j) h (by simp) hp
      · exact step (.inr i) (.inl j) h (by simp) hp
      · have h1 := congrArg Fin.val h
        have hi := i.isLt
        have hj := j.isLt
        simp only [f] at h1
        have : i = j := Fin.ext (by split_ifs at h1 <;> omega)
        exact this ▸ hp
  refine IsMinor.trans (minor_of_map (φ := id) Function.injective_id ?_) (Wagner.quotient_minor P)
  have key (a b : Fin (s + 3)) (h : a.val < b.val) :
      (shrink (completeBipartiteGraph (Fin (s + 2)) (Fin (s + 2))) f).Adj a b := by
    have hb := b.isLt
    refine ⟨fun e => h.ne (congrArg Fin.val e), ?_⟩
    by_cases h1 : b.val = s + 1
    · refine ⟨.inr ⟨a.val, by omega⟩, .inl ⟨b.val, by omega⟩, Fin.ext ?_, rfl, by simp⟩
      simp only [f]
      rw [if_pos (by omega)]
    · refine ⟨.inl ⟨a.val, by omega⟩, .inr ⟨if b.val < s + 1 then b.val else s + 1, ?_⟩, rfl,
        Fin.ext ?_, by simp⟩
      · split <;> omega
      · simp only [f]
        split_ifs <;> omega
  intro a b hab
  rcases lt_or_gt_of_ne fun e : a.val = b.val => hab.ne (Fin.ext e) with h | h
  · exact key a b h
  · exact (key b a h).symm

/-- The s + 1 contractions in the complete bipartite graph leave a cross edge.
Any extra vertices on the second side can be deleted first. -/
theorem bipartite_contractions (hn : s + 3 ≤ n) :
    (completeGraph (Fin (s + 3))).IsMinor
      (completeBipartiteGraph (Fin (s + 2)) (Fin n)) := by
  refine (complete_in_bipartite s).trans
    (minor_of_map (φ := Sum.map id (Fin.castLE (by omega)))
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective _⟩) ?_)
  rintro (i | i) (j | j) hij <;> simp_all

/-- Identify independent vertex i with path vertex i for i = 0, …, s.
The last two path vertices are consecutive and are kept separate. -/
theorem fan_contractions (hn : s + 3 ≤ n) :
    (completeGraph (Fin (s + 3))).IsMinor (fanGraph s n) := by
  let f : Fin (s + 1) ⊕ Fin (s + 3) → Fin (s + 3)
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => j
  have P : Parts (fanGraph s (s + 3)) f := by
    refine parts_of_propagate (fun c => ⟨.inr c, rfl⟩) ?_
    rintro p (i | i) (j | j) h hp step
    · have e := congrArg Fin.val h
      have eq : i = j := Fin.ext e
      exact eq ▸ hp
    · exact step (.inl i) (.inr j) h trivial hp
    · exact step (.inr i) (.inl j) h trivial hp
    · exact (show i = j from h) ▸ hp
  have sub : (fanGraph s (s + 3)).IsMinor (fanGraph s n) := by
    refine minor_of_map (φ := Sum.map id (Fin.castLE hn))
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective _⟩) ?_
    rintro (i | i) (j | j) h
    · exact h.elim
    · trivial
    · trivial
    have e := pathGraph_adj.mp (show (pathGraph (s + 3)).Adj i j from h)
    exact pathGraph_adj.mpr e
  refine IsMinor.trans (minor_of_map (φ := id) Function.injective_id ?_)
    ((Wagner.quotient_minor P).trans sub)
  have key (a b : Fin (s + 3)) (h : a.val < b.val) :
      (shrink (fanGraph s (s + 3)) f).Adj a b := by
    refine ⟨fun e => h.ne (congrArg Fin.val e), ?_⟩
    by_cases ha : a.val < s + 1
    · exact ⟨.inl ⟨a.val, ha⟩, .inr b, rfl, rfl, trivial⟩
    exact ⟨.inr a, .inr b, rfl, rfl, pathGraph_adj.mpr (.inl (by omega))⟩
  intro a b hab
  rcases lt_or_gt_of_ne fun e : a.val = b.val => hab.ne (Fin.ext e) with h | h
  · exact key a b h
  exact (key b a h).symm

/-- At most s + 1 branch sets meet the first side. Two must lie entirely
on the other side, where they cannot be joined by an edge. -/
theorem bipartite_no_complete (s n : ℕ) :
    (completeBipartiteGraph (Fin (s + 1)) (Fin n)).IsKMinorFree (s + 3) := by
  rintro ⟨M⟩
  let I := univ.filter fun i => ∃ a : Fin (s + 1), Sum.inl a ∈ M.branchSet i
  have upper : I.card ≤ s + 1 := by
    have pick (i : I) := (mem_filter.mp i.property).2
    choose a ha using pick
    have inj : Function.Injective a := by
      intro i j e
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (M.disjoint i.val j.val ne) (ha i) (e.symm ▸ ha j)
    simpa using Fintype.card_le_of_injective a inj
  have lower : 1 < (Iᶜ : Finset _).card := by
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp lower
  obtain ⟨a, ha, b, hb, edge⟩ := M.adjacent i j ne
  cases a with
  | inl a => exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, a, ha⟩)
  | inr a =>
    cases b with
    | inl b => exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, b, hb⟩)
    | inr b => simp at edge

/-- Smaller first sides give subgraphs of the same example. -/
theorem bipartite_smaller {u : ℕ} (hu : u < s) (n : ℕ) :
    (completeBipartiteGraph (Fin (u + 2)) (Fin n)).IsKMinorFree (s + 3) := by
  -- Embed the smaller first side, keeping the whole second side.
  let f : Fin (u + 2) ⊕ Fin n → Fin (s + 1) ⊕ Fin n :=
    Sum.map (Fin.castLE (by omega)) id
  have inj : Function.Injective f :=
    Sum.map_injective.mpr ⟨Fin.castLE_injective _, Function.injective_id⟩
  have sub : ∀ i j, (completeBipartiteGraph (Fin (u + 2)) (Fin n)).Adj i j →
      (completeBipartiteGraph (Fin (s + 1)) (Fin n)).Adj (f i) (f j) := by
    rintro (i | i) (j | j) hij <;> simp_all [f]
  have free := bipartite_no_complete s n
  exact IsHMinorFree.minor free (minor_of_map inj sub)

theorem minorClosed_complete (t : ℕ) :
    MinorClosed (fun _ _ G => G.IsKMinorFree t) :=
  fun _ _ _ _ _ _ hG hH => IsHMinorFree.minor hG hH

end SimpleGraph.Contacts
