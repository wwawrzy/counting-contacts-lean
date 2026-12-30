/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SumsOfContacts

/-!
# Lemma 3.3. The equality case

In H[X] Lemma 2.1 holds with equality. Put back one singleton y and
apply Lemma 2.1 again. The increase in the bound is six. Every neighbor
of y gains one contact and y has at least two contacts. This determines
the possible degrees of y. Their sum then determines the number of threes.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} [Fintype V] [Fintype C] {H : SimpleGraph V} {f : V → C}
  {X : Finset V} {x y : V}

section Independent

omit [Fintype C]

/-- If there are no edges in the complement then all its incident edges
go to X. -/
theorem link_of_no_edges
    (zero : (H.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card = 0)
    (hy : y ∉ X) (he : H.Adj y x) : x ∈ X := by
  by_contra hn
  let a : ↥((Xᶜ : Finset V) : Set V) := ⟨y, mem_compl.mpr hy⟩
  let b : ↥((Xᶜ : Finset V) : Set V) := ⟨x, mem_compl.mpr hn⟩
  have edge : s(a, b) ∈ (H.induce ((Xᶜ : Finset V) : Set V)).edgeFinset :=
    mem_edgeFinset.mpr he
  exact (card_pos.mpr ⟨_, edge⟩).not_ge zero.le

/-- With Y independent, every edge at a vertex of Y is a cut edge. -/
theorem independent_cut (H : SimpleGraph V) (X : Finset V)
    (link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X) :
    (∑ y ∈ Xᶜ, (nbr H y).card) = (edgesBetween H X Xᶜ).card := by
  have zero : arcs H Xᶜ Xᶜ = 0 := by
    refine sum_eq_zero fun y hy => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro x hx
    exact mem_compl.mp (mem_within.mp hx).1 (link (mem_compl.mp hy) (mem_within.mp hx).2)
  rw [edgesBetween_card _ _ _ disjoint_compl_right, ← sum_deg_on H Xᶜ X, zero,
    add_zero, arcs_symm H X Xᶜ]

/-- Express the contacts of X as the contacts in H[X] and |E(X,Y)|. -/
theorem contacts_and_degrees (H : SimpleGraph V) (sep : Separate f X)
    (link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X) :
    (∑ x ∈ X, k H f x) =
      (∑ x, k (H.induce (X : Set V)) (labels f X) x) + ∑ y ∈ Xᶜ, (nbr H y).card := by
  rw [independent_cut H X link]
  exact contacts_and_cut sep

omit [Fintype V] in
/-- Each old neighbor of y gains the new label once. All other
vertices of X keep exactly the same contacts. -/
theorem gain_at (sep : Separate f X) (hy : y ∉ X) (hx : x ∈ X) :
    kept H f (insert y X) x = kept H f X x + if H.Adj y x then 1 else 0 := by
  have fresh : f y ∉ (other H f X x).image f := by
    intro h
    obtain ⟨z, hz, eq⟩ := mem_image.mp h
    exact hy ((sep y hy z eq.symm).symm ▸ (mem_other.mp hz).1.1)
  have different : f y ≠ f x := fun e => hy ((sep y hy x e).symm ▸ hx)
  by_cases e : H.Adj y x
  · have add : other H f (insert y X) x = insert y (other H f X x) := by
      ext z
      by_cases h : z = y
      · subst z
        simp only [mem_other, mem_insert, e.symm, true_or, true_and, iff_true]
        exact different
      simp only [mem_other, mem_insert, h, false_or]
    rw [kept, add, image_insert, card_insert_of_notMem fresh, if_pos e]
    rfl
  have same : other H f (insert y X) x = other H f X x := by
    ext z
    by_cases h : z = y
    · subst z
      simp only [mem_other, show ¬ H.Adj x y from fun h => e h.symm, and_false, false_and]
    simp only [mem_other, mem_insert, h, false_or]
  rw [kept, same, if_neg e, add_zero]
  rfl

/-- Add y, as a singleton, to the induced graph on X. Its neighbors gain
one contact each, and y contributes all its own contacts. -/
theorem insert_singleton_contacts (sep : Separate f X)
    (link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X) (hy : y ∉ X) :
    (∑ v, k (H.induce (↑(insert y X : Finset V) : Set V)) (labels f (insert y X)) v) =
      (∑ v, k (H.induce (X : Set V)) (labels f X) v) + (nbr H y).card + k H f y := by
  have new : kept H f (insert y X) y = k H f y := by
    have sep' : Separate f (insert y X) := fun z hz => sep z fun h => hz (mem_insert_of_mem h)
    have empty : withinSet H (insert y X)ᶜ y = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨mem, he⟩ := mem_within.mp hz
      exact mem_compl.mp mem (mem_insert_of_mem (link hy he))
    rw [contacts_split sep' y, empty, card_empty, add_zero]
  have neighbors : (X.filter fun x => H.Adj y x) = nbr H y := by
    ext x
    rw [mem_filter, mem_nbr]
    exact ⟨And.right, fun h => ⟨link hy h, h⟩⟩
  have gains := sum_congr (s₁ := X) rfl fun x hx => gain_at (H := H) sep hy hx
  rw [sum_add_distrib, sum_boole, Nat.cast_id, neighbors] at gains
  rw [kept_sum, kept_sum, sum_insert hy, new, gains, add_comm (k H f y)]

end Independent

/-- The order and the number of parts each increase by one. -/
theorem six_increase (S : Sphere H) (P : Parts H f) (sep : Separate f X)
    (big : 4 ≤ X.card) (link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X)
    (inside : (∑ x, k (H.induce (X : Set V)) (labels f X) x) + 12 =
      2 * X.card + 4 * (Fintype.card C - Xᶜ.card)) (hy : y ∉ X) :
    (nbr H y).card + k H f y ≤ 6 := by
  let Z := insert y X
  -- Adding y gives one contact at each neighbor and k_y at y.
  have added := insert_singleton_contacts sep link hy
  change (∑ v, k (H.induce (Z : Set V)) (labels f Z) v) = _ at added
  -- The bound on H[X] was attained. It grows by only 2 + 4.
  have sep' : Separate f Z := fun z hz => sep z fun h => hz (mem_insert_of_mem h)
  have order : Fintype.card ↥(Z : Set V) = Z.card := Fintype.card_coe Z
  have size : Z.card = X.card + 1 := card_insert_of_notMem hy
  have fresh : f y ∉ X.image f := by
    intro h
    obtain ⟨z, hz, e⟩ := mem_image.mp h
    exact hy ((sep y hy z e.symm).symm ▸ hz)
  have parts : (Z.image f).card = Fintype.card C - Xᶜ.card + 1 := by
    rw [show Z = insert y X from rfl, image_insert, card_insert_of_notMem fresh,
      (sep.partition P).2]
  have after := planar_total (V := ↥(Z : Set V)) (C := Z.image f)
    (planar_minorClosed _ _ _ _ S.plane.isPlanar (IsMinor.of_induce H _))
    (sep'.induce P) (by omega)
  rw [order, Fintype.card_coe, parts, size] at after
  omega

/-- Sum of the degrees outside X in Lemma 3.3. Each edge leaving X counts once.
The equality for the contacts in H[X] and q = m + 4 give the deficit four. -/
theorem outside_degree_sum (P : Parts H f) (sep : Separate f X)
    (link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X)
    (qeq : X.card + 4 = Fintype.card C)
    (total : (∑ x ∈ X, k H f x) = 6 * X.card)
    (inside : (∑ x, k (H.induce (X : Set V)) (labels f X) x) + 12 =
      2 * X.card + 4 * (Fintype.card C - Xᶜ.card)) :
    (∑ y ∈ Xᶜ, (nbr H y).card) + 4 = 4 * Xᶜ.card := by
  have edges := contacts_and_degrees H sep link
  have parts := sep.card_eq P
  omega

/-- Compared with all degrees equal to four, each vertex of degree three
lowers the sum by one. The total deficit is four. -/
theorem four_threes (H : SimpleGraph V) (X : Finset V)
    (cases : ∀ y ∉ X, (nbr H y).card = 3 ∨ (nbr H y).card = 4)
    (sum : (∑ y ∈ Xᶜ, (nbr H y).card) + 4 = 4 * Xᶜ.card) :
    (Xᶜ.filter fun y => (nbr H y).card = 3).card = 4 := by
  have count := sum_congr (s₁ := Xᶜ) rfl fun y hy =>
    show (nbr H y).card + (if (nbr H y).card = 3 then 1 else 0) = 4 from by
      have := cases y (mem_compl.mp hy)
      split <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id] at count
  omega

/-- The three conclusions of Lemma 3.3. In (a) we count neighbors
rather than labels. Property (b) says that all edges at a vertex outside X
go to X. Property (c) counts the threes and describes the remaining vertices. -/
structure SixEquality (H : SimpleGraph V) (f : V → C) (X : Finset V) : Prop where
  six : ∀ x ∈ X, (other H f univ x).card = 6
  unique : ∀ {x}, x ∈ X → Set.InjOn f {y | H.Adj x y ∧ f y ≠ f x}
  link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X
  four : (Xᶜ.filter fun y => (nbr H y).card = 3).card = 4
  cases : ∀ y ∉ X, (nbr H y).card = 3 ∨ ((nbr H y).card = 4 ∧ k H f y = 2)

/-- Lemma 3.3. The contact lower bounds on both sides are hypotheses. -/
theorem six_equality (S : Sphere H) (P : Parts H f) (hq : 8 ≤ Fintype.card C)
    (qeq : X.card + 4 = Fintype.card C) (high : ∀ x ∈ X, 6 ≤ k H f x)
    (sep : Separate f X) (two : ∀ y ∉ X, 2 ≤ k H f y) :
    SixEquality H f X := by
  have big : 4 ≤ X.card := by omega
  -- Each of the m vertices of X contributes at least six contacts.
  have lower := sum_le_sum high
  rw [sum_const, smul_eq_mul] at lower
  -- Lemma 2.4 gives the upper bound and its equality case.
  obtain ⟨upper, sharp⟩ := edge_count_sharp S P sep big
  have total : (∑ x ∈ X, k H f x) = 6 * X.card := by omega
  have six (x) (hx : x ∈ X) : k H f x = 6 := by
    exact ((sum_eq_sum_iff_of_le high).mp (by rw [sum_const, smul_eq_mul]; omega) x hx).symm
  -- Use all three conclusions of the equality case of Lemma 2.4.
  obtain ⟨zero, inside, fact⟩ := sharp (by omega)
  -- Part (a). Each foreign neighbor accounts for a different contact.
  have unique := (contact_degrees P sep).2 fact
  have neighbors (x) (hx : x ∈ X) : (other H f univ x).card = 6 := by
    have inj : Set.InjOn f (↑(other H f univ x) : Set V) :=
      fun _ hu _ hv => unique x hx ⟨(mem_other.mp hu).1.2, (mem_other.mp hu).2⟩
        ⟨(mem_other.mp hv).1.2, (mem_other.mp hv).2⟩
    have count := card_image_of_injOn inj
    rw [other_image] at count
    exact count.symm.trans (six x hx)
  -- Part (b). There is no edge with both ends outside X.
  have link : ∀ {y x}, y ∉ X → H.Adj y x → x ∈ X := fun {_ _} => link_of_no_edges zero
  -- Part (c). Compute the sum before bounding the individual degrees.
  have sum := outside_degree_sum P sep link qeq total inside
  -- For each y outside X the new contacts total at most six and k_y ≥ 2.
  have limit (y) (hy : y ∉ X) :
      (nbr H y).card ≤ 4 ∧ ((nbr H y).card = 4 → k H f y = 2) := by
    have := six_increase S P sep big link inside hy
    have := two y hy
    omega
  -- The minimum degree is three. Each degree three accounts for one missing unit.
  have cases (y) (hy : y ∉ X) :
      (nbr H y).card = 3 ∨ ((nbr H y).card = 4 ∧ k H f y = 2) := by
    have := S.min_three (big.trans (card_le_univ X)) y
    have := limit y hy
    omega
  have four := four_threes H X (fun y hy => (cases y hy).imp_right And.left) sum
  exact ⟨neighbors, fun {_} hx => unique _ hx, link, four, cases⟩

end SimpleGraph.Contacts
