/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Contacts in a connected partition

A labelling `f : V → C` names the parts. We count labels once, even if a vertex
has several neighbours with the same label. The graph and the number of labels
can be arbitrary here. In particular these definitions do not assume any bounds.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

/-- Each label occurs and its fibre induces a connected subgraph. -/
structure Parts (G : SimpleGraph V) (f : V → C) : Prop where
  onto : Function.Surjective f
  conn : ∀ c, (G.induce {x | f x = c}).Preconnected

variable {G H : SimpleGraph V} {f : V → C}

/-- Grow a predicate along edges within the part of its starting vertex. -/
lemma Parts.propagate (P : Parts G f) {p : V → Prop} {x y : V}
    (hxy : f x = f y) (hx : p x)
    (step : ∀ u v, f u = f v → G.Adj u v → p u → p v) : p y := by
  let s : Set V := {z | f z = f y}
  let a : s := ⟨x, hxy⟩
  let b : s := ⟨y, rfl⟩
  have hr : (G.induce s).Reachable a b := P.conn (f y) a b
  have aux : ∀ w : s, Relation.ReflTransGen (G.induce s).Adj a w → p w.val := by
    intro w hw
    induction hw with
    | refl => exact hx
    | @tail u v _ he ih =>
      exact step u v ((show f u = f y from u.property).trans
        (show f v = f y from v.property).symm) he ih
  exact aux b ((reachable_iff_reflTransGen _ _).mp hr)

/-- Singleton parts always form a connected partition. -/
theorem singleton_parts (G : SimpleGraph V) : Parts G id where
  onto := Function.surjective_id
  conn := by
    intro c u v
    have e : u = v := Subtype.ext ((show u.val = c from u.property).trans
      (show v.val = c from v.property).symm)
    exact e ▸ Reachable.rfl

variable [Fintype V]

/-- Open neighbourhood as a finite set. -/
def nbr (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)

@[simp] lemma mem_nbr {x y : V} : y ∈ nbr G x ↔ G.Adj x y := by simp [nbr]

lemma card_nbr (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (nbr G x).card = G.degree x := by
  have e : nbr G x = G.neighborFinset x := by ext; simp
  rw [e, card_neighborFinset_eq_degree]

/-- The other parts containing a neighbour of x. -/
def foreign (G : SimpleGraph V) (f : V → C) (x : V) : Finset C :=
  ((nbr G x).image f).erase (f x)

/-- Contact number, denoted by k in the paper. -/
def k (G : SimpleGraph V) (f : V → C) (x : V) : ℕ := (foreign G f x).card

@[simp] lemma mem_foreign {x : V} {c : C} :
    c ∈ foreign G f x ↔ c ≠ f x ∧ ∃ y, G.Adj x y ∧ f y = c := by
  simp [foreign]

/-- A closed neighbourhood meets precisely one part besides the contacts. -/
lemma closed_labels (G : SimpleGraph V) (f : V → C) (x : V) :
    ((insert x (nbr G x)).image f).card = k G f x + 1 := by
  rw [image_insert, ← insert_erase (mem_insert_self (f x) ((nbr G x).image f)),
    erase_insert_eq_erase, card_insert_of_notMem (notMem_erase _ _)]
  rfl

theorem k_le_labels [Fintype C] (G : SimpleGraph V) (f : V → C) (x : V) :
    k G f x + 1 ≤ Fintype.card C := by
  rw [← closed_labels]
  exact card_le_univ _

theorem k_le_nbr (G : SimpleGraph V) (f : V → C) (x : V) :
    k G f x ≤ (nbr G x).card :=
  (card_le_card (erase_subset _ _)).trans card_image_le

theorem k_id (G : SimpleGraph V) (x : V) : k G id x = (nbr G x).card := by
  have hn : x ∉ nbr G x := by simp
  simp [k, foreign, hn]

theorem k_mono (h : G ≤ H) (f : V → C) (x : V) : k G f x ≤ k H f x := by
  refine card_le_card ?_
  intro c hc
  obtain ⟨hne, y, he, hy⟩ := mem_foreign.mp hc
  exact mem_foreign.mpr ⟨hne, y, h he, hy⟩

/-- Vertices with at least r contacts. -/
def heavy (G : SimpleGraph V) (f : V → C) (r : ℕ) : Finset V :=
  univ.filter fun x => r ≤ k G f x

@[simp] lemma mem_heavy {x : V} {r : ℕ} : x ∈ heavy G f r ↔ r ≤ k G f x := by
  simp [heavy]

theorem heavy_empty [Fintype C] {r : ℕ} (h : Fintype.card C ≤ r) :
    heavy G f r = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have := k_le_labels G f x
  exact (Nat.not_succ_le_self _) (this.trans (h.trans (mem_heavy.mp hx)))

theorem heavy_sum_le (G : SimpleGraph V) (f : V → C) (r : ℕ) :
    r * (heavy G f r).card ≤ ∑ x ∈ heavy G f r, k G f x := by
  simpa [mul_comm] using sum_le_sum (s := heavy G f r) (f := fun _ => r)
    (g := k G f) (fun _ hx => mem_heavy.mp hx)

end SimpleGraph.Contacts
