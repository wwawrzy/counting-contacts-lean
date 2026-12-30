/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MdsLean.Contacts.Pieces
import MdsLean.Contacts.Counting

/-!
# Components in a closed neighborhood

Restrict the forest of the parts to a set A. The roots are precisely the
vertices with no parent edge in A. The correspondence between these roots
and connected components gives the forest identity used in Lemma 2.1.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Forest

variable {V C : Type} {G : SimpleGraph V} {f : V → C} {R : Finset V}
  (F : Forest G f R) (A : Finset V)

/-- The graph F[A]. Every retained edge is indexed by its child. -/
def restricted : SimpleGraph A where
  Adj u v := (u.val ∈ F.inside A ∧ F.up u.val = v.val) ∨
    (v.val ∈ F.inside A ∧ F.up v.val = u.val)
  symm := fun _ _ h => h.symm
  loopless := ⟨by
    intro x h
    rcases h with h | h <;> exact (F.step x.val (F.mem_inside.mp h.1).2.1).1.ne h.2.symm⟩

/-- The child determines one unordered edge inside A. Every such edge
has a unique child, since the height strictly decreases towards the parent. -/
def childEdge (v : ↥(F.inside A)) : Sym2 ↥A :=
  s(⟨v.val, (F.mem_inside.mp v.property).1⟩,
    ⟨F.up v.val, (F.mem_inside.mp v.property).2.2⟩)

theorem childEdge_injective : Function.Injective (F.childEdge A) := by
  intro u v eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact Subtype.ext (congrArg (fun a : A => a.val) h.1)
  have e : u.val = F.up v.val := congrArg (fun a : A => a.val) h.1
  have e' : F.up u.val = v.val := congrArg (fun a : A => a.val) h.2
  have hu := (F.step u.val (F.mem_inside.mp u.property).2.1).2
  have hv := (F.step v.val (F.mem_inside.mp v.property).2.1).2
  rw [← e, ← e'] at hv
  omega

theorem edges :
    (F.restricted A).edgeFinset.card = (F.inside A).card := by
  have eq : (F.restricted A).edgeFinset = univ.image (F.childEdge A) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeFinset, mem_edgeSet, mem_image]
      constructor
      · rintro (⟨hi, h⟩ | ⟨hj, h⟩)
        · exact ⟨⟨i.val, hi⟩, mem_univ _, Sym2.eq_iff.mpr (.inl ⟨rfl, Subtype.ext h⟩)⟩
        exact ⟨⟨j.val, hj⟩, mem_univ _, Sym2.eq_iff.mpr (.inr ⟨rfl, Subtype.ext h⟩)⟩
      rintro ⟨v, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨v.property, rfl⟩
      exact .inr ⟨v.property, rfl⟩
  rw [eq, card_image_of_injective _ (F.childEdge_injective A), card_univ, Fintype.card_coe]

theorem subgraph : F.restricted A ≤ G.induce (A : Set V) := by
  rintro i j (⟨h, e⟩ | ⟨h, e⟩)
  · have edge := (F.step i.val (F.mem_inside.mp h).2.1).1
    rw [e] at edge
    exact edge
  have edge := (F.step j.val (F.mem_inside.mp h).2.1).1
  rw [e] at edge
  exact edge.symm

/-- Stop at the first missing parent edge. -/
def top (x : A) : ↥(A \ F.inside A) :=
  if h : x.val ∈ F.inside A then
    top ⟨F.up x.val, (F.mem_inside.mp h).2.2⟩
  else ⟨x.val, mem_sdiff.mpr ⟨x.property, h⟩⟩
termination_by F.ht x.val
decreasing_by exact (F.step x.val (F.mem_inside.mp h).2.1).2

def vertex (r : ↥(A \ F.inside A)) : A := ⟨r.val, (mem_sdiff.mp r.property).1⟩

theorem top_vertex (r : ↥(A \ F.inside A)) : F.top A (F.vertex A r) = r := by
  rw [top, dif_neg (show (F.vertex A r).val ∉ F.inside A from (mem_sdiff.mp r.property).2)]
  rfl

theorem top_of_edge {x y : A} (inA : x.val ∈ F.inside A) (he : F.up x.val = y.val) :
    F.top A x = F.top A y := by
  rw [top, dif_pos inA]
  have e : (⟨F.up x.val, (F.mem_inside.mp inA).2.2⟩ : A) = y := Subtype.ext he
  exact congrArg (F.top A) e

/-- Each component has only one root. -/
theorem top_of_walk {x y : A} (p : (F.restricted A).Walk x y) : F.top A x = F.top A y := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    refine Eq.trans ?_ ih
    rcases h with h | h
    · exact F.top_of_edge A h.1 h.2
    · exact (F.top_of_edge A h.1 h.2).symm

/-- Each component contains a root. -/
theorem to_top (x : A) : (F.restricted A).Reachable x (F.vertex A (F.top A x)) := by
  induction x using WellFounded.induction (measure (fun i : A => F.ht i.val)).wf with
  | h x ih =>
    by_cases inA : x.val ∈ F.inside A
    · let y : A := ⟨F.up x.val, (F.mem_inside.mp inA).2.2⟩
      have edge : (F.restricted A).Adj x y := .inl ⟨inA, rfl⟩
      rw [F.top_of_edge A (y := y) inA rfl]
      exact edge.reachable.trans (ih y (F.step _ (F.mem_inside.mp inA).2.1).2)
    rw [top, dif_neg inA]
    exact Reachable.rfl

/-- The bijection counts the components including isolated vertices. -/
def components : (F.restricted A).ConnectedComponent ≃ ↥(A \ F.inside A) where
  toFun := ConnectedComponent.lift (F.top A) (fun _ _ p _ => F.top_of_walk A p)
  invFun := fun r => (F.restricted A).connectedComponentMk (F.vertex A r)
  left_inv := by
    intro c
    refine ConnectedComponent.ind (fun x => ?_) c
    exact ConnectedComponent.sound (F.to_top A x).symm
  right_inv := F.top_vertex A

theorem components_count :
    Nat.card (F.restricted A).ConnectedComponent + (F.restricted A).edgeFinset.card = A.card := by
  rw [F.edges, Nat.card_congr (F.components A), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

/-- The label of a part is constant on a component. -/
theorem one_part {x y : A} (p : (F.restricted A).Walk x y) : f x.val = f y.val := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    refine Eq.trans ?_ ih
    rcases h with h | h
    · exact (F.same _).symm.trans (congrArg f h.2)
    · exact (congrArg f h.2.symm).trans (F.same _)

theorem labels_le_components :
    (A.image f).card ≤ Nat.card (F.restricted A).ConnectedComponent := by
  let label : (F.restricted A).ConnectedComponent → A.image f :=
    ConnectedComponent.lift (fun x : A => ⟨f x.val, mem_image_of_mem f x.property⟩)
      (fun _ _ p _ => Subtype.ext (F.one_part A p))
  have onto : Function.Surjective label := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact ⟨(F.restricted A).connectedComponentMk ⟨x, hx⟩, rfl⟩
  letI : Fintype (F.restricted A).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (A.image f)]
  exact Fintype.card_le_of_surjective label onto

/-- Apply the two component counts to N[v]. -/
theorem neighborhood [Fintype V] (v : V) :
    k G f v + (F.inside (ball G v)).card ≤ (nbr G v).card := by
  have labels := F.labels_le_components (ball G v)
  have count := F.components_count (ball G v)
  rw [F.edges, card_ball] at count
  rw [show ((ball G v).image f).card = _ from closed_labels G f v] at labels
  omega

variable [Fintype V] [Fintype C]

/-- With one representative of each label, the forest on that part is
a spanning tree. The top of every vertex is the same representative. -/
theorem spanning_tree (hr : R.card = Fintype.card C)
    (roots : ∀ c, ∃ v ∈ R, f v = c) (c : C) :
    let A := univ.filter (fun v => f v = c)
    F.restricted A ≤ G.induce (A : Set V) ∧ (F.restricted A).IsTree := by
  let A := univ.filter (fun v => f v = c)
  obtain ⟨r, mem, label⟩ := roots c
  have rep : r ∈ A := mem_filter.mpr ⟨mem_univ _, label⟩
  have onto : R.image f = univ := eq_univ_of_forall fun d => mem_image.mpr (roots d)
  have unique : Set.InjOn f R := card_image_iff.mp (by rw [onto, card_univ, hr])
  have single : A \ F.inside A = {r} := by
    ext x
    rw [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hx, miss⟩
      have h := (mem_filter.mp hx).2
      have root : x ∈ R := by
        by_contra hn
        exact miss (F.mem_inside.mpr ⟨hx, hn,
          mem_filter.mpr ⟨mem_univ _, (F.same x).trans h⟩⟩)
      exact unique root mem (h.trans label.symm)
    rintro rfl
    exact ⟨rep, fun h => (F.mem_inside.mp h).2.1 mem⟩
  have connected : (F.restricted A).Connected := by
    refine {preconnected := ?_, nonempty := ⟨⟨r, rep⟩⟩}
    intro x y
    have root (v : A) : (F.top A v).val = r := by
      have h := (F.top A v).property
      exact mem_singleton.mp ((congrArg (fun t : Finset V => (F.top A v).val ∈ t) single).mp h)
    have e : F.top A x = F.top A y := Subtype.ext ((root x).trans (root y).symm)
    have path := F.to_top A x
    rw [e] at path
    exact path.trans (F.to_top A y).symm
  refine ⟨F.subgraph A, isTree_iff_connected_and_card.mpr ⟨connected, ?_⟩⟩
  have count := card_sdiff_add_card_eq_card (show F.inside A ⊆ A from filter_subset _ _)
  rw [single, card_singleton] at count
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, F.edges, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  exact (Nat.add_comm _ _).trans count

include F in
/-- Add the edge counts of the spanning trees of the parts. Each
nonroot contributes its unique parent edge, and each part contributes
one root. In total the forest has n − q edges. -/
theorem tree_sum (hr : R.card = Fintype.card C)
    (roots : ∀ c, ∃ v ∈ R, f v = c) :
    (univ \ R).card + Fintype.card C = Fintype.card V := by
  let P (c : C) := univ.filter fun v => f v = c
  have by_part (c : C) :
      ((univ \ R).filter fun v => f v = c).card + 1 = (P c).card := by
    have tree := (F.spanning_tree hr roots c).2
    have card := tree.card_edgeFinset
    change (F.restricted (P c)).edgeFinset.card + 1 = Fintype.card (P c) at card
    have inside : F.inside (P c) = (univ \ R).filter fun v => f v = c := by
      ext v
      simp only [F.mem_inside, P, mem_filter, mem_univ, true_and, F.same, mem_sdiff]
      tauto
    rwa [F.edges, inside, Fintype.card_coe] at card
  have totals := sum_congr (s₁ := univ) rfl fun c _ => by_part c
  have edges := card_eq_sum_card_fiberwise (s := univ \ R) (f := f) (t := univ) fun _ _ =>
    mem_univ _
  have vertices := card_eq_sum_card_fiberwise (s := univ) (f := f) (t := univ) fun _ _ =>
    mem_univ _
  unfold P at totals
  rwa [sum_add_distrib, ← edges, ← vertices, sum_const, smul_eq_mul, mul_one,
    card_univ, card_univ] at totals

end Forest

/-- Sum the local inequalities. Each of the n − q forest edges has both
ends in the neighborhoods of its two ends and of two common neighbors. -/
theorem forest_contacts {V C : Type} [Fintype V] [Fintype C] {G : SimpleGraph V} {f : V → C}
    (P : Parts G f) (sides : TwoSides G) :
    (∑ x, k G f x) + 4 * Fintype.card V ≤ (∑ x, (nbr G x).card) + 4 * Fintype.card C := by
  obtain ⟨R, hr, hR⟩ := P.representatives
  obtain ⟨F⟩ := P.forest hR
  have e := F.tree_sum hr hR
  have localSum := sum_le_sum (s := univ) (fun x _ => F.neighborhood x)
  rw [sum_add_distrib] at localSum
  have count := F.four_count le_rfl sides
  omega

end SimpleGraph.Contacts
