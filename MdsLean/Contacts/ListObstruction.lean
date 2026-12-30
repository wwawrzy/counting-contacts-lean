/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.ColoringLink
import MdsLean.Contacts.Linkage

/-!
# Why both graph families obstruct clustered list coloring

We follow the block construction of Dvořák and Norin, *Islands in
minor-closed classes. I*, Lemma 5. We allow a common larger number of
blocks for the two graphs in Theorem 1.5. The lists on the independent
side are pairwise disjoint. A word records one choice from each list.
In the join, the last coordinate supplies the additional color.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

open Wagner

variable {V Color : Type} {G : SimpleGraph V} {c : ℕ} {paint : V → Color}

/-- A bound on the order of every connected monochromatic subgraph. -/
def Small (G : SimpleGraph V) (c : ℕ) (paint : V → Color) : Prop :=
  ∀ X : Finset V, (G.induce (X : Set V)).Connected →
    (∀ v ∈ X, ∀ w ∈ X, paint v = paint w) → X.card ≤ c

/-- All neighbors of u in its color lie in the same component as u. -/
theorem Small.star (limit : Small G c paint) (u : V) (X : Finset V)
    (edges : ∀ v ∈ X, G.Adj u v) (same : ∀ v ∈ X, paint v = paint u) :
    X.card ≤ c := by
  let S := insert u X
  have hu : u ∈ S := mem_insert_self _ _
  have conn : Linked G (S : Set V) := by
    intro P x y hx hy px step
    have pu : P u := by
      rcases mem_insert.mp hx with rfl | hx'
      · exact px
      exact step x u hx hu (edges x hx').symm px
    rcases mem_insert.mp hy with rfl | hy'
    · exact pu
    exact step u y hu hy (edges y hy') pu
  have mono (v) (hv : v ∈ S) : paint v = paint u := by
    rcases mem_insert.mp hv with rfl | h
    · rfl
    exact same v h
  exact (card_le_card (subset_insert u X)).trans
    (limit S (conn.bag hu) fun v hv w hw => (mono v hv).trans (mono w hw).symm)

/-- The extra color cannot be used on an entire path of c + 1 vertices. -/
theorem Small.path (limit : Small G c paint) (v : Fin (c + 1) → V)
    (inj : Function.Injective v)
    (edges : ∀ i j, (pathGraph (c + 1)).Adj i j → G.Adj (v i) (v j))
    (same : ∀ i j, paint (v i) = paint (v j)) : False := by
  have conn : Linked (pathGraph (c + 1)) Set.univ :=
    linked_iff.mpr ((induceUnivIso _).connected_iff.mpr (pathGraph_connected c)).preconnected
  let X := univ.image v
  have hX : Linked G (X : Set V) := by
    rw [show X = univ.image v from rfl, coe_image, coe_univ]
    exact conn.image fun i j _ _ => edges i j
  have hx : v 0 ∈ X := mem_image_of_mem _ (mem_univ _)
  have size := limit X (hX.bag hx) (by
    intro x h y k
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    obtain ⟨j, _, rfl⟩ := mem_image.mp k
    exact same i j)
  simp [X, card_image_of_injective _ inj] at size

/-- Among more than r c disjoint blocks, at least one avoids all the
colors on the r common neighbors. Otherwise choose a match in each
block. One common neighbor gets more than c matches. -/
theorem Small.gap {r b : ℕ} (limit : Small G c paint) (hb : r * c < b)
    (u : Fin r → V) (x : Fin b → Fin (c + 1) → V)
    (separate : ∀ i j k l, x i k = x j l → i = j)
    (edges : ∀ i j k, G.Adj (u i) (x j k)) :
    ∃ j, ∀ k i, paint (x j k) ≠ paint (u i) := by
  by_contra! h
  choose k i hi using h
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card i (n := c) (by simpa using hb)
  let Y := univ.filter fun j => i j = a
  let f (j : Fin b) := x j (k j)
  have inj : Function.Injective f := fun j l => separate j l _ _
  have bound : (Y.image f).card ≤ c := by
    refine limit.star (u a) _ ?_ ?_
    · intro v hv
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact edges a j _
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact (hi j).trans (congrArg (paint ∘ u) (mem_filter.mp hj).2)
  rw [card_image_of_injective _ inj] at bound
  exact ha.not_ge bound

namespace Obstruction

/-- For each possible choice from the disjoint lists on the left,
reserve t c + 1 consecutive blocks of c + 1 vertices on the right.
The last coordinate is a spare color in the join with a path. -/
def length (t c : ℕ) := Fintype.card (Fin t → Fin t) * (t * c + 1) * (c + 1)

variable {r t c : ℕ}

theorem length_pos : 1 ≤ length t c := by
  letI : Nonempty (Fin t → Fin t) := ⟨id⟩
  exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)) (Nat.succ_pos _)

def atPos (a : Fin t → Fin t) (j : Fin (t * c + 1)) (k : Fin (c + 1)) : Fin (length t c) :=
  finProdFinEquiv (finProdFinEquiv (Fintype.equivFin _ a, j), k)

theorem atPos_inj {a : Fin t → Fin t} {i j : Fin (t * c + 1)} {k l : Fin (c + 1)}
    (h : atPos a i k = atPos a j l) : i = j ∧ k = l := by
  have e := finProdFinEquiv.injective h
  exact ⟨congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.fst e)), congrArg Prod.snd e⟩

theorem atPos_adj (a : Fin t → Fin t) (j : Fin (t * c + 1)) (k l : Fin (c + 1))
    (h : (pathGraph (c + 1)).Adj k l) :
    (pathGraph (length t c)).Adj (atPos a j k) (atPos a j l) := by
  rw [pathGraph_adj] at h ⊢
  simp only [atPos, finProdFinEquiv_apply_val]
  omega

def word (x : Fin (length t c)) : Fin t → Fin t :=
  (Fintype.equivFin _).symm (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1

@[simp] theorem word_atPos (a : Fin t → Fin t) (j : Fin (t * c + 1)) (k : Fin (c + 1)) :
    word (atPos a j k) = a := by
  simp only [word, atPos, Equiv.symm_apply_apply]

def lists (h : r ≤ t) : Fin r ⊕ Fin (length t c) → Finset (Fin t × Fin t)
  | .inl i => univ.image fun z => (i.castLE h, z)
  | .inr x => univ.image fun i => (i, word x i)

theorem full (h : r ≤ t) (v : Fin r ⊕ Fin (length t c)) : t ≤ (lists h v).card := by
  cases v with
  | inl i =>
    have inj : Function.Injective (fun z : Fin t => (i.castLE h, z)) :=
      fun _ _ e => congrArg Prod.snd e
    simp only [lists, card_image_of_injective _ inj, card_univ, Fintype.card_fin, le_refl]
  | inr x =>
    have inj : Function.Injective (fun i : Fin t => (i, word x i)) :=
      fun _ _ e => congrArg Prod.fst e
    simp only [lists, card_image_of_injective _ inj, card_univ, Fintype.card_fin, le_refl]

/-- Select the word determined by the colors actually used on the
independent vertices. In the block given by the pigeonhole argument
every index of a used color is at least r. -/
theorem missing (h : r ≤ t)
    {G : SimpleGraph (Fin r ⊕ Fin (length t c))}
    (cross : ∀ i x, G.Adj (.inl i) (.inr x))
    {paint : Fin r ⊕ Fin (length t c) → Fin t × Fin t}
    (ok : ∀ v, paint v ∈ lists h v) (limit : Small G c paint) :
    ∃ (a : Fin t → Fin t) (j : Fin (t * c + 1)), ∀ k, ∃ i : Fin t,
      r ≤ i.val ∧ paint (.inr (atPos a j k)) = (i, a i) := by
  let a (i : Fin t) := if hi : i.val < r then (paint (.inl ⟨i.val, hi⟩)).2 else i
  have left (i : Fin r) : paint (.inl i) = (i.castLE h, a (i.castLE h)) := by
    obtain ⟨z, _, hz⟩ := mem_image.mp (ok (.inl i))
    simp [a, i.isLt, ← hz]
  let x (j : Fin (t * c + 1)) (k : Fin (c + 1)) : Fin r ⊕ Fin (length t c) :=
    .inr (atPos a j k)
  have size := Nat.lt_succ_of_le (Nat.mul_le_mul_right c h)
  obtain ⟨j, gap⟩ := limit.gap size Sum.inl x
    (fun _ _ _ _ e => (atPos_inj (Sum.inr.inj e)).1) (fun i j k => cross i _)
  refine ⟨a, j, fun k => ?_⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp (ok (.inr (atPos a j k)))
  simp only [word_atPos] at hi
  refine ⟨i, ?_, hi.symm⟩
  by_contra! hr
  exact gap k ⟨i, hr⟩ (hi.symm.trans (left ⟨i, hr⟩).symm)

end Obstruction

open Obstruction in
/-- The list obstruction of Dvořák and Norin, Lemma 5. The same n
excludes both graphs. For t = 1 the second graph is just a path. -/
theorem list_obstruction {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    {t : ℕ} (ht : 1 ≤ t) (h : ClusteredLists F t) : ColoringExclusions F t := by
  obtain ⟨c, valid⟩ := h
  refine ⟨Obstruction.length t c, length_pos, ?_, ?_⟩
  · intro hG
    let hrt : t ≤ t := le_rfl
    obtain ⟨paint, ok, limit⟩ := valid _ _ hG _ (lists hrt) (full hrt)
    obtain ⟨a, j, avoid⟩ := missing hrt (fun _ _ => Or.inl ⟨rfl, rfl⟩) ok limit
    obtain ⟨i, outside, _⟩ := avoid 0
    exact i.isLt.not_ge outside
  · intro hG
    let hrt : t - 1 ≤ t := Nat.sub_le _ _
    obtain ⟨paint, ok, limit⟩ := valid _ _ hG _ (lists hrt) (full hrt)
    obtain ⟨a, j, avoid⟩ := missing hrt (fun _ _ => trivial) ok limit
    let v (k : Fin (c + 1)) : Fin (t - 1) ⊕ Fin (Obstruction.length t c) :=
      .inr (atPos a j k)
    apply Small.path limit v
    · exact fun _ _ e => (atPos_inj (Sum.inr.inj e)).2
    · exact atPos_adj a j
    intro k l
    obtain ⟨i, hi, hki⟩ := avoid k
    obtain ⟨i', hi', hli⟩ := avoid l
    have e : i = i' := Fin.ext (by omega)
    exact hki.trans (e ▸ hli.symm)

end Islands
end SimpleGraph.Contacts
