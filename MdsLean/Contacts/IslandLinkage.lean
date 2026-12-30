/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/


import MdsLean.Contacts.IslandMenger

/-!
# Selecting linked cuts with regular intersections

Divide the sequence into blocks. A failure to find enough disjoint
paths in any block reduces the maximum order of the cuts. After
finding a linkage, thin the sequence so that, along each path, the
intersections with the selected cuts are constant or injective.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Islands

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p q b n m k : ℕ}

theorem block_mono (i : Fin k) : StrictMono (fun j : Fin n => finProdFinEquiv (i, j)) := by
  intro j l h
  change (finProdFinEquiv (i, j)).val < (finProdFinEquiv (i, l)).val
  simp only [finProdFinEquiv_apply_val]
  omega

theorem block_before {i j : Fin k} (h : i < j) (u v : Fin n) :
    finProdFinEquiv (i, u) < finProdFinEquiv (j, v) := by
  change (finProdFinEquiv (i, u)).val < (finProdFinEquiv (j, v)).val
  simp only [finProdFinEquiv_apply_val]
  have z := Nat.mul_le_mul_left n (show i.val + 1 ≤ j.val from h)
  rw [Nat.mul_succ] at z
  omega

/-- Split the sequence into k successive blocks. If a block admits
the required linkage, keep that block. Otherwise select one cut of
lower order in each block. The old gaps keep the new cuts apart. -/
theorem compress (C : Cuts G b (p + 1) (k * (n + 1))) :
    (∃ (D : Cuts G b (p + 1) (n + 1)) (P : Linkage G (p + 1)), ∀ i, P.Meets (D.cut i)) ∨
    Nonempty (Cuts G b p k) := by
  let row (i : Fin k) := C.subseq (fun j : Fin (n + 1) => finProdFinEquiv (i, j)) (block_mono i)
  by_cases some : ∃ (i : Fin k) (P : Linkage G (p + 1)), ∀ j, P.Meets ((row i).cut j)
  · obtain ⟨i, P, ok⟩ := some
    exact .inl ⟨row i, P, ok⟩
  have lower (i : Fin k) : ∃ D : Cut G, ((row i).cut 0).Before D ∧
      D.Before ((row i).cut (Fin.last n)) ∧ D.middle.card < p + 1 :=
    (link_or_lower (row i)).resolve_left fun ⟨P, ok⟩ => some ⟨i, P, ok⟩
  choose D first last small using lower
  refine .inr ⟨⟨D, fun i => (card_le_card (first i).2).trans ((row i).small 0),
    fun i => Nat.le_of_lt_succ (small i), ?_, ?_⟩⟩
  · intro i j h
    rcases h.eq_or_lt with rfl | lt
    · exact Cut.Before.refl _
    exact (last i).trans ((C.before (block_before lt (Fin.last n) 0).le).trans (first j))
  intro i j h
  obtain ⟨x, hx⟩ := C.gap (block_before h (Fin.last n) 0)
  obtain ⟨r, l⟩ := mem_inter.mp hx
  exact ⟨x, mem_inter.mpr ⟨(last i).2 r, (first j).1 l⟩⟩

/-- Each failure reduces the bound on the order by one. Thus a
sufficiently long sequence always yields a linked sequence, possibly
of lower order. -/
theorem linked_sequence (C : Cuts G b p ((n + 1) ^ (p + 1))) :
    ∃ q ≤ p, ∃ (D : Cuts G b q (n + 1)) (P : Linkage G q), ∀ i, P.Meets (D.cut i) := by
  induction p with
  | zero =>
    rw [zero_add, pow_one] at C
    rcases link_or_lower C with ⟨P, h⟩ | ⟨_, _, _, h⟩
    · exact ⟨0, le_rfl, C, P, h⟩
    exact (Nat.not_lt_zero _ h).elim
  | succ p ih =>
    rw [pow_succ] at C
    rcases compress C with ⟨D, P, link⟩ | ready
    · exact ⟨_, le_rfl, D, P, link⟩
    obtain ⟨E⟩ := ready
    obtain ⟨q, hq, rest⟩ := ih E
    exact ⟨q, Nat.le_succ_of_le hq, rest⟩

variable {α β γ : Type} {n k : ℕ}

/-- On the selected indices a coordinate is either constant or injective. -/
def Regular (f : α → β) (S : Finset α) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, f i = f j) ∨ Set.InjOn f (S : Set α)

theorem Regular.mono {f : α → β} {S T : Finset α} (h : Regular f S) (sub : T ⊆ S) :
    Regular f T :=
  h.imp (fun ok i hi j hj => ok i (sub hi) j (sub hj)) (fun ok => ok.mono sub)

/-- A large fiber gives a constant coordinate. Otherwise take a
representative of each image value. -/
theorem one_coordinate (f : α → β) (S : Finset α) (size : n * n < S.card) :
    ∃ T ⊆ S, n ≤ T.card ∧ Regular f T := by
  let Y := S.image f
  by_cases few : Y.card ≤ n
  · have maps (x) (hx : x ∈ S) : f x ∈ Y := mem_image_of_mem _ hx
    obtain ⟨y, _, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
      ((Nat.mul_le_mul_right n few).trans_lt size)
    refine ⟨_, filter_subset _ _, many.le, .inl ?_⟩
    exact fun i hi j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨a, _⟩ := card_pos.mp ((Nat.zero_le _).trans_lt size)
  letI : Nonempty α := ⟨a⟩
  have pre (y) (hy : y ∈ Y) : ∃ x ∈ S, f x = y := mem_image.mp hy
  choose! g inside value using pre
  have inj : Set.InjOn g (Y : Set β) := by
    intro i hi j hj e
    exact (value i hi).symm.trans ((congrArg f e).trans (value j hj))
  refine ⟨Y.image g, ?_, ?_, .inr ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact inside y hy
  · rw [card_image_iff.mpr inj]
    exact (lt_of_not_ge few).le
  intro i hi j hj eq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  exact congrArg g ((value a ha).symm.trans (eq.trans (value b hb)))

/-- The number needed before thinning k coordinates. -/
def need (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => need n k * need n k + 1

theorem need_mono (n : ℕ) : Monotone (need n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [need]
  exact Nat.le_succ_of_le (Nat.le_mul_self _)

theorem regular_subset (f : γ → α → β) (I : Finset γ) (S : Finset α)
    (size : need n I.card ≤ S.card) :
    ∃ T ⊆ S, n ≤ T.card ∧ ∀ j ∈ I, Regular (f j) T := by
  induction I using Finset.induction_on generalizing S with
  | empty => exact ⟨S, Subset.rfl, by simpa [need] using size, by simp⟩
  | @insert j I hj ih =>
    rw [card_insert_of_notMem hj, need] at size
    obtain ⟨U, us, hu, reg⟩ := one_coordinate (f j) S size
    obtain ⟨T, tu, ht, good⟩ := ih U hu
    refine ⟨T, tu.trans us, ht, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact reg.mono tu
    exact good i hi

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p q b n m k : ℕ}

/-- On each path the meeting vertices either all coincide or are
pairwise distinct. Each separator is covered by the meeting vertices. -/
structure LinkedCuts (G : SimpleGraph V) [Fintype V] (b q n : ℕ) where
  row : Cuts G b q n
  paths : Linkage G q
  meet : Fin q → Fin n → V
  on_path : ∀ a i, meet a i ∈ (paths.track a).vertices
  on_cut : ∀ a i, meet a i ∈ (row.cut i).middle
  covers : ∀ i, ∀ v ∈ (row.cut i).middle, ∃ a, meet a i = v
  regular : ∀ a, (∀ i j, meet a i = meet a j) ∨ Function.Injective (meet a)

/-- Counting the q disjoint paths shows that a separator of order
at most q consists exactly of their q meeting vertices. -/
theorem fill (P : Linkage G q) {A : Cut G} (width : A.middle.card ≤ q)
    (z : Fin q → V) (path : ∀ a, z a ∈ (P.track a).vertices)
    (cut : ∀ a, z a ∈ A.middle) :
    ∀ v ∈ A.middle, ∃ a, z a = v := by
  have inj : Function.Injective z := by
    intro a b eq
    by_contra h
    exact Set.disjoint_left.mp (P.separate a b h) (path a) (eq.symm ▸ path b)
  have incl : univ.image z ⊆ A.middle := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact cut a
  have eq := eq_of_subset_of_card_le incl (by
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    exact width)
  intro x hx
  obtain ⟨a, _, e⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ univ.image z)
  exact ⟨a, e⟩

/-- Thin the sequence, one path at a time, keeping its order. -/
theorem regular_sequence (C : Cuts G b q k) (P : Linkage G q)
    (link : ∀ i, P.Meets (C.cut i)) (size : need n q ≤ k) :
    Nonempty (LinkedCuts G b q n) := by
  have hit (a i) := link i a
  choose z onP onC using hit
  have enough : need n (univ : Finset (Fin q)).card ≤ (univ : Finset (Fin k)).card := by
    simpa using size
  obtain ⟨S, _, many, reg⟩ := regular_subset z univ univ enough
  obtain ⟨U, us, cardU⟩ := exists_subset_card_eq many
  let f := U.orderEmbOfFin cardU
  have inS (i) : f i ∈ S := us (U.orderEmbOfFin_mem cardU i)
  refine ⟨⟨C.subseq f f.strictMono, P, fun a i => z a (f i), fun a i => onP a (f i),
    fun a i => onC a (f i), ?_, ?_⟩⟩
  · intro i
    exact fill P (C.width (f i)) (fun a => z a (f i)) (fun a => onP a (f i))
      (fun a => onC a (f i))
  intro a
  rcases reg a (mem_univ _) with fixed | moving
  · exact .inl fun i j => fixed _ (inS i) _ (inS j)
  exact .inr fun i j h => f.injective (moving (inS i) (inS j) h)

/-- Sufficient length before applying Menger's theorem and thinning. -/
def chainLength (p n : ℕ) := (need n p + 1) ^ (p + 1)

theorem aligned (C : Cuts G b p (chainLength p n)) :
    ∃ q ≤ p, Nonempty (LinkedCuts G b q n) := by
  obtain ⟨q, hq, row, P, link⟩ := linked_sequence C
  have enough : need n q ≤ need n p + 1 := Nat.le_succ_of_le (need_mono n hq)
  exact ⟨q, hq, regular_sequence row P link enough⟩

end Islands
end SimpleGraph.Contacts
