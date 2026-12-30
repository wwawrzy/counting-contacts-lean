/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Sweep

/-!
# Lemma 3.1. The blocks of neighbors along a replacement path

Write s = r − 2. Split off the last segment at mark (n−1)s + 1 and
use the same u and the same marked positions for the first n − 1 segments.
Consecutive segments overlap at the boundary position. The first and
last include the remaining neighbors at the two ends of the list.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {S : Sphere T}
  {f : V → C} {v : V} {p : ℕ → V} {pos : ℕ → ℕ} {l s n : ℕ}

namespace ChosenArc

variable (A : ChosenArc S f v p pos l)
include A in
theorem endpoint : PathEnd T f v := fun i j hi hj ei ej =>
  S.next_inj hi hj ((A.prev i hi ei).trans (A.prev j hj ej).symm)

namespace Swept

variable {A : ChosenArc S f v p pos l} {B : SimpleGraph (Option V)}
  {D : Slide B (repeatAt f v) (some v) none} {k : ℕ} (E : A.Swept (pos k) D)
include E

/-- At the new endpoint the original arc up to the boundary is still visible. -/
theorem shorter (hk : k ≤ l) :
    ChosenArc D.S (repeatAt f v) none (fun i => some (p i)) pos k where
  zero := A.zero
  mono h hj := A.mono h (hj.trans hk)
  fresh hj hi := A.fresh (hj.trans hk) hi
  adj i hi := (E.first _).mpr (.inr ⟨i, hi, rfl⟩)
  next := E.before
  simple hi hj he := A.simple (hi.trans (A.le hk le_rfl)) (hj.trans (A.le hk le_rfl))
    (Option.some.inj he)
  other i hi := A.other i (hi.trans (A.le hk le_rfl))
  prev w hw eq := by
    have h : w = some v := by
      by_contra hn
      exact D.outer w hw hn eq
    rw [h]; exact E.fixed

theorem paths (hl : 1 ≤ l) (P : Parts T f) (pT : Paths T f) : Paths B (repeatAt f v) :=
  E.transfer.inside.paths (A.endpoint.extend P pT A.tile.cx (A.ready hl).only)

theorem parts (P : Parts T f) : Parts B (repeatAt f v) :=
  E.transfer.inside.parts (P.repeatAt A.tile.cx)

theorem away {i j : V} (hi : i ≠ v) (hj : j ≠ v) :
    T.Adj i j ↔ B.Adj (some i) (some j) :=
  E.transfer.away _ _ (mt Option.some.inj hi) (Option.some_ne_none i)
    (mt Option.some.inj hj) (Option.some_ne_none j)

end Swept

end ChosenArc

/-- The drawing of one replacement. Indices of path vertices start at zero.
The embedding j sends v to the last vertex of the path. -/
structure PathReplacement (T : SimpleGraph V) (f : V → C) (v : V) (p : ℕ → V)
    (pos : ℕ → ℕ) (s n : ℕ) (G : SimpleGraph W) (g : W → C) (j : V → W)
    (w : ℕ → W) : Prop where
  inj : Function.Injective j
  labels : ∀ a, g (j a) = f a
  away : ∀ a b, a ≠ v → b ≠ v → (T.Adj a b ↔ G.Adj (j a) (j b))
  -- The old neighbors are distributed along the path.
  sent : ∀ a, T.Adj v a → ∃ i < n, G.Adj (w i) (j a)
  only : ∀ i < n, ∀ a, a ≠ v → G.Adj (w i) (j a) → T.Adj v a ∧
    (p 0 = a ∨ (∃ h ≤ pos ((i + 1) * s + 1), (i = 0 ∨ pos (i * s + 1) ≤ h) ∧ p h = a) ∨
      (i + 1 = n ∧ ∀ h, 0 < h → h < pos (n * s + 1) → p h ≠ a))
  no_chord : ∀ i k, i < k → k < n → G.Adj (w i) (w k) → i + 1 = k
  cover : ∀ z, (∃ i < n, w i = z) ∨ ∃ a, a ≠ v ∧ j a = z
  avoids : ∀ i < n, ∀ a, a ≠ v → w i ≠ j a
  distinct : ∀ i < n, ∀ h < n, w i = w h → i = h
  part : ∀ i < n, g (w i) = f v
  last : w (n - 1) = j v
  path : ∀ i, i + 1 < n → G.Adj (w i) (w (i + 1))
  fixed : ∀ i < n, G.Adj (w i) (j (p 0))
  block : ∀ i < n, ∀ a, pos (i * s + 1) ≤ a → a ≤ pos ((i + 1) * s + 1) →
    G.Adj (w i) (j (p a))
  front : ∀ a ≤ pos 1, G.Adj (w 0) (j (p a))
  back : ∀ a, T.Adj v a → (∀ i, 0 < i → i < pos (n * s + 1) → p i ≠ a) → G.Adj (j v) (j a)

namespace PathReplacement

variable {G : SimpleGraph W} {g : W → C} {j : V → W} {w : ℕ → W}
  (R : PathReplacement T f v p pos s n G g j w)

include R in
/-- Exactly the old neighbors see the replacement path. Since all of it
lies in the part of v, every other vertex keeps its set of contacts. -/
theorem unchanged (a : V) (ha : a ≠ v) : foreign G g (j a) = foreign T f a := by
  ext c
  rw [mem_foreign, mem_foreign, R.labels]
  constructor
  · rintro ⟨hn, z, hz, eq⟩
    rcases R.cover z with ⟨i, hi, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨hn, v, (R.only i hi a ha hz.symm).1.symm, (R.part i hi).symm.trans eq⟩
    exact ⟨hn, b, (R.away a b ha hb).mpr hz, (R.labels b).symm.trans eq⟩
  rintro ⟨hn, b, hb, eq⟩
  by_cases e : b = v
  · subst b
    obtain ⟨i, hi, he⟩ := R.sent a hb.symm
    exact ⟨hn, w i, he.symm, (R.part i hi).trans eq⟩
  exact ⟨hn, j b, (R.away a b ha e).mp hb, (R.labels b).trans eq⟩

theorem one (A : ChosenArc S f v p pos (1 * s + 1)) :
    PathReplacement T f v p pos s 1 T f id (fun _ => v) where
  inj := Function.injective_id
  labels _ := rfl
  away _ _ _ _ := Iff.rfl
  sent _ ha := ⟨0, by decide, ha⟩
  only i hi a _ e := by
    refine ⟨e, .inr ?_⟩
    by_cases h : ∃ t, 0 < t ∧ t < pos (1 * s + 1) ∧ p t = a
    · obtain ⟨t, _, ht, eq⟩ := h
      have zero : i = 0 := by omega
      exact .inl ⟨t, by simpa only [zero, zero_add] using ht.le, .inl zero, eq⟩
    exact .inr ⟨by omega, fun t hp ht eq => h ⟨t, hp, ht, eq⟩⟩
  no_chord _ _ _ _ _ := by omega
  cover z := by
    by_cases h : z = v
    · exact .inl ⟨0, by decide, h.symm⟩
    exact .inr ⟨z, h, rfl⟩
  avoids _ _ _ h := Ne.symm h
  distinct i hi h hh _ := by omega
  part _ _ := rfl
  last := rfl
  path i hi := by omega
  fixed _ _ := A.adj 0 (Nat.zero_le _)
  block i hi a _ ha := by
    have : i = 0 := by omega
    subst i
    exact A.adj a ha
  front a ha := A.adj a (ha.trans (A.le (by omega) le_rfl))
  back _ h _ := h

omit [Fintype W] in
/-- The suffix vertex is adjacent to u, the boundary position and every
remaining neighbor. Earlier blocks retain all their edges. -/
theorem append {B : SimpleGraph (Option V)} {D : Slide B (repeatAt f v) (some v) none}
    {A : ChosenArc S f v p pos ((n + 1) * s + 1)} (hn : 1 ≤ n)
    (E : A.Swept (pos (n * s + 1)) D) {j : Option V → W}
    (R : PathReplacement B (repeatAt f v) none (fun i => some (p i)) pos s n G g j w) :
    PathReplacement T f v p pos s (n + 1) G g (fun z => j (some z))
      (fun i => if i < n then w i else j (some v)) := by
  have limit : n * s + 1 ≤ (n + 1) * s + 1 := by rw [Nat.succ_mul]; omega
  have upto := A.le limit le_rfl
  have retained (a b : V) := R.away (some a) (some b) (Option.some_ne_none _) (Option.some_ne_none _)
  have old (i) (hi : i < n) : w i ≠ j (some v) := R.avoids _ hi _ (Option.some_ne_none _)
  refine ⟨R.inj.comp (Option.some_injective _), fun a => R.labels (some a),
    fun a b ha hb => (E.away ha hb).trans (retained a b),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    by_cases h : ∃ t, 0 < t ∧ t < pos (n * s + 1) ∧ p t = a
    · obtain ⟨t, _, ht, eq⟩ := h
      obtain ⟨i, hi, e⟩ := R.sent _ ((E.first a).mpr (.inr ⟨t, ht.le, eq⟩))
      exact ⟨i, by omega, by rw [if_pos hi]; exact e⟩
    refine ⟨n, by omega, ?_⟩
    rw [if_neg (by omega : ¬ n < n)]
    exact (retained v a).mp ((E.last a).mpr ⟨ha, fun t hp ht eq => h ⟨t, hp, ht, eq⟩⟩)
  · intro i hi a ha edge
    split at edge
    next hin =>
      obtain ⟨e, loc⟩ := R.only i hin (some a) (Option.some_ne_none _) edge
      obtain ⟨t, ht, eq⟩ := ((E.first a).mp e).resolve_left ha
      refine ⟨eq ▸ A.adj t (ht.trans upto), ?_⟩
      rcases loc with e | ⟨b, hb, lo, e⟩ | ⟨last, rest⟩
      · exact .inl (Option.some.inj e)
      · exact .inr (.inl ⟨b, hb, lo, Option.some.inj e⟩)
      rcases Nat.eq_zero_or_pos t with rfl | posT
      · exact .inl eq
      have endT : t = pos (n * s + 1) :=
        ht.eq_or_lt.resolve_right fun h => rest _ posT h (congrArg some eq)
      refine .inr (.inl ⟨t, by rw [last]; exact ht, .inr ?_, eq⟩)
      rw [endT]
      exact A.le (Nat.add_le_add_right (Nat.mul_le_mul_right _ hin.le) _) limit
    have eq : i = n := by omega
    subst i
    obtain ⟨adj, skipped⟩ := (E.last a).mp ((retained v a).mpr edge)
    refine ⟨adj, .inr ?_⟩
    by_cases h : ∃ t, 0 < t ∧ t < pos ((n + 1) * s + 1) ∧ p t = a
    · obtain ⟨t, hp, ht, e⟩ := h
      exact .inl ⟨t, ht.le, .inr (le_of_not_gt fun h => skipped t hp h e), e⟩
    exact .inr ⟨rfl, fun t hp ht e => h ⟨t, hp, ht, e⟩⟩
  · intro i k ik hk e
    have hi : i < n := by omega
    rw [if_pos hi] at e
    split at e
    next h => exact R.no_chord i k ik h e
    have eq : k = n := by omega
    subst k
    rcases (R.only i hi (some v) (Option.some_ne_none _) e).2 with h | ⟨t, ht, _, h⟩ | h
    · exact ((A.adj 0 (Nat.zero_le _)).ne (Option.some.inj h.symm)).elim
    · have h' := Nat.add_le_add_right (Nat.mul_le_mul_right s hi) 1
      exact ((A.adj _ (ht.trans (A.le (h'.trans limit) le_rfl))).ne (Option.some.inj h.symm)).elim
    exact h.1
  · intro z
    rcases R.cover z with ⟨i, hi, rfl⟩ | ⟨a, ha, rfl⟩
    · exact .inl ⟨i, by omega, if_pos hi⟩
    cases a with
    | none => exact (ha rfl).elim
    | some a =>
      by_cases h : a = v
      · subst a
        exact .inl ⟨n, by omega, if_neg (by omega)⟩
      exact .inr ⟨a, h, rfl⟩
  · intro i hi a ha
    split
    · exact R.avoids _ (by omega) _ (Option.some_ne_none _)
    exact fun e => ha (Option.some.inj (R.inj e.symm))
  · intro i hi h hh eq
    split_ifs at eq with h1 h2 h2
    · exact R.distinct _ h1 _ h2 eq
    · exact (old i h1 eq).elim
    · exact (old h h2 eq.symm).elim
    omega
  · intro i hi
    split
    · exact R.part _ (by omega)
    exact R.labels (some v)
  · simp
  · intro i hi
    rw [if_pos (by omega : i < n)]
    split
    · exact R.path _ (by omega)
    have eq : i = n - 1 := by omega
    rw [eq, R.last]
    apply R.back (some v) D.edge.symm
    intro a _ ha e
    exact (A.adj a (ha.le.trans upto)).ne (Option.some.inj e.symm)
  · intro i hi
    split
    · exact R.fixed _ (by omega)
    exact (retained _ _).mp (E.fixed ▸ D.xb)
  · intro i hi a lo up
    split
    · exact R.block i (by omega) a lo up
    have eq : i = n := by omega
    subst i
    exact (retained _ _).mp (E.suffix a lo up)
  · intro a ha
    rw [if_pos (by omega : 0 < n)]
    exact R.front a ha
  intro a ha rest
  apply (retained _ _).mp
  exact (E.last _).mpr ⟨ha, fun i h h' => rest i h (h'.trans_le upto)⟩

end PathReplacement

/-- Replace v by n vertices. Each step uses the prefix ending at the last
chosen boundary of the shorter path. -/
theorem replace_arc (hs : 1 ≤ s) (hn : 1 ≤ n) (A : ChosenArc S f v p pos (n * s + 1))
    (P : Parts T f) (pT : Paths T f) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (g : W → C) (j : V → W) (w : ℕ → W),
      Nonempty (Sphere G) ∧ Parts G g ∧ Paths G g ∧ PathReplacement T f v p pos s n G g j w := by
  induction n, hn using Nat.le_induction generalizing V with
  | base => exact ⟨V, inferInstance, T, f, id, fun _ => v, ⟨S⟩, P, pT, PathReplacement.one A⟩
  | succ n hn ih =>
    have limit : n * s + 1 ≤ (n + 1) * s + 1 := by rw [Nat.succ_mul]; omega
    have positive : 1 ≤ pos (n * s + 1) := by
      have := A.mono (show 0 < n * s + 1 by omega) limit
      rw [A.zero] at this
      exact this
    obtain ⟨B, D, E⟩ := A.sweep (by omega) positive (A.le limit le_rfl)
    obtain ⟨W, _, G, g, j, w, sphere, parts, paths, R⟩ :=
      ih (E.shorter limit) (E.parts P) (E.paths (by omega) P pT)
    exact ⟨W, inferInstance, G, g, _, _, sphere, parts, paths, PathReplacement.append hn E R⟩

end SimpleGraph.Contacts
