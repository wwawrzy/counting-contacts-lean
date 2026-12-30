/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Pieces

/-!
# Lemmas 2.2 and 4.3. Add one vertex at a time

Start with the vertices in R, keeping one label for each of them.
If a part contains an unassigned vertex, its connectivity gives an
edge from an assigned vertex u to an unassigned vertex v in that part.
Assign v to the seed of u. In the contraction interpretation this is
an edge from v to the surviving seed, even when u has already been
contracted. We record both edges at each step.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


variable {V C : Type} {G : SimpleGraph V} {f : V → C} {R A : Finset V} {r : V → R}

/-- The current image fixes unassigned vertices. Each assigned vertex
has already been merged into its seed. -/
def current (A : Finset V) (r : V → R) (v : V) : V :=
  if v ∈ A then (r v).val else v

/-- Identify v with w. In the fixed ambient type the index v becomes
isolated and will be omitted when the graph on the seeds is taken. -/
def mergeAt (v w x : V) : V := if x = v then w else x

/-- Two consecutive identifications give the quotient by the composite map. -/
theorem shrink_comp_eq {W Z : Type} (G : SimpleGraph V) (a : V → W) (b : W → Z) :
    shrink (shrink G a) b = shrink G (b ∘ a) := by
  ext i j
  constructor
  · rintro ⟨ne, u, v, hu, hv, _, x, y, hx, hy, he⟩
    exact ⟨ne, x, y, (congrArg b hx).trans hu, (congrArg b hy).trans hv, he⟩
  rintro ⟨ne, x, y, hx, hy, he⟩
  exact ⟨ne, a x, a y, hx, hy, fun h => ne (hx.symm.trans ((congrArg b h).trans hy)),
    x, y, rfl, rfl, he⟩

/-- The new assignment changes the current graph by precisely one
contraction. Every other unassigned vertex remains fixed. -/
theorem contract_current (G : SimpleGraph V) (r : V → R) {v : V} (u : V)
    (hv : v ∉ A) (seeds : R ⊆ A) :
    shrink (shrink G (current A r)) (mergeAt v (r u).val) =
      shrink G (current (insert v A) (Function.update r v (r u))) := by
  rw [shrink_comp_eq]
  congr 1
  funext x
  by_cases e : x = v
  · subst x
    simp [current, mergeAt, hv]
  have ne : (r x).val ≠ v := fun h => hv (h ▸ seeds (r x).property)
  by_cases assigned : x ∈ A <;> simp [current, mergeAt, e, assigned, ne]

/-- Each constructor after the initial one adds precisely one vertex. -/
inductive Growth (G : SimpleGraph V) (f : V → C) (R : Finset V) :
    Finset V → (V → R) → Prop where
  | start (r : V → R) (fixed : ∀ a : R, r a.val = a) : Growth G f R R r
  | assign {A : Finset V} {r : V → R} (before : Growth G f R A r)
      (u v : V) (hu : u ∈ A) (hv : v ∉ A) (same : f u = f v) (edge : G.Adj u v)
      (move : (shrink G (current A r)).Adj (r u).val v)
      (effect : shrink (shrink G (current A r)) (mergeAt v (r u).val) =
        shrink G (current (insert v A) (Function.update r v (r u)))) :
      Growth G f R (insert v A) (Function.update r v (r u))

namespace Growth

variable (H : Growth G f R A r)
include H

theorem seeds : R ⊆ A := by
  induction H with
  | start => exact Subset.rfl
  | assign _ _ _ _ _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem fixed (a : R) : r a.val = a := by
  induction H with
  | start _ h => exact h a
  | assign before u v hu hv same edge move effect ih =>
    rw [Function.update_of_ne (show a.val ≠ v from fun h => hv (h ▸ before.seeds a.property)), ih]

theorem label (x : V) (hx : x ∈ A) : f (r x).val = f x := by
  induction H generalizing x with
  | start r h => exact congrArg (fun z : R => f z.val) (h ⟨x, hx⟩)
  | @assign A r before u v hu hv same edge move effect ih =>
    by_cases h : x = v
    · subst x
      rw [Function.update_self]
      exact (ih u hu).trans same
    rw [Function.update_of_ne h]
    exact ih x ((mem_insert.mp hx).resolve_left h)

/-- The edge from the new vertex to an assigned neighbor becomes
an edge to that neighbor's seed in the current graph. -/
theorem move {u v : V} (hu : u ∈ A) (hv : v ∉ A) (edge : G.Adj u v) :
    (shrink G (current A r)).Adj (r u).val v := by
  have ne : (r u).val ≠ v := fun h => hv (h ▸ H.seeds (r u).property)
  exact ⟨ne, u, v, if_pos hu, if_neg hv, edge⟩

/-- The assigned vertices of each seed remain connected. -/
theorem connected {p : V → Prop}
    (step : ∀ u ∈ A, ∀ v ∈ A, r u = r v → G.Adj u v → p u → p v)
    (x : V) (hx : x ∈ A) : p x ↔ p (r x).val := by
  induction H generalizing x with
  | start r h => rw [show (r x).val = x from congrArg Subtype.val (h ⟨x, hx⟩)]
  | @assign A r before u v hu hv same edge move effect ih =>
    have keep (w) (hw : w ∈ A) : Function.update r v (r u) w = r w :=
      Function.update_of_ne (show w ≠ v from fun eq => hv (eq ▸ hw)) _ _
    have prev (w) (hw : w ∈ A) : p w ↔ p (r w).val := by
      refine ih ?_ w hw
      intro a ha b hb eq
      exact step _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
        (by rw [keep a ha, keep b hb, eq])
    rcases mem_insert.mp hx with eq | old
    · subst x
      have u' : u ∈ insert v A := mem_insert_of_mem hu
      have v' : v ∈ insert v A := mem_insert_self _ _
      have equal : Function.update r v (r u) u = Function.update r v (r u) v := by
        rw [keep u hu, Function.update_self]
      rw [Function.update_self]
      exact (show p v ↔ p u from
        ⟨step v v' u u' equal.symm edge.symm, step u u' v v' equal edge⟩).trans (prev u hu)
    rw [keep x old]
    exact prev x old

variable [Fintype V]

/-- As long as an unassigned vertex remains, use connectivity inside
its part to find an edge where the assigned set can be enlarged. -/
theorem advance (P : Parts G f) (root : ∀ c, ∃ v ∈ R, f v = c) (h : A ≠ univ) :
    ∃ u ∈ A, ∃ v ∉ A, f u = f v ∧ G.Adj u v := by
  by_contra! none
  apply h
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨v, hv, eq⟩ := root (f x)
  refine P.propagate (p := fun z => z ∈ A) eq (H.seeds hv) ?_
  intro a b hab he ha
  exact by_contra fun hb => none a ha b hb hab he

omit H in
theorem finish {A : Finset V} {r : V → R} (B : Growth G f R A r) (P : Parts G f)
    (root : ∀ c, ∃ v ∈ R, f v = c) :
    ∃ t, Growth G f R univ t := by
  by_cases h : A = univ
  · exact ⟨r, h ▸ B⟩
  obtain ⟨u, hu, v, hv, same, edge⟩ := B.advance P root h
  exact finish (B.assign u v hu hv same edge (B.move hu hv edge)
    (contract_current G r u hv B.seeds)) P root
termination_by Fintype.card V - A.card
decreasing_by
  have lt := card_lt_card (ssubset_univ_iff.mpr h)
  rw [card_univ] at lt
  rw [card_insert_of_notMem hv]
  omega

end Growth

/-- The order of the assignments certifies that every fiber is connected. -/
structure Grown (G : SimpleGraph V) (f : V → C) (R : Finset V) [Fintype V] where
  rep : V → R
  order : Growth G f R univ rep

variable [Fintype V]

theorem Parts.grow (P : Parts G f) (hr : R.Nonempty) (root : ∀ c, ∃ v ∈ R, f v = c) :
    Nonempty (Grown G f R) := by
  obtain ⟨z, hz⟩ := hr
  let r : V → R := fun x => if h : x ∈ R then ⟨x, h⟩ else ⟨z, hz⟩
  have start : Growth G f R R r := .start r (fun a => dif_pos a.property)
  obtain ⟨t, h⟩ := start.finish P root
  exact ⟨⟨t, h⟩⟩

namespace Grown

variable (B : Grown G f R)

theorem rep_root (a : R) : B.rep a.val = a := B.order.fixed a

theorem rep_label (x : V) : f (B.rep x).val = f x := B.order.label x (mem_univ _)

theorem climb {p : V → Prop}
    (step : ∀ u v, B.rep u = B.rep v → G.Adj u v → p u → p v)
    (x : V) : p x ↔ p (B.rep x).val :=
  B.order.connected (fun u _ v _ => step u v) x (mem_univ _)

theorem pieces : Parts G B.rep := by
  refine parts_of_propagate (fun a => ⟨a.val, B.rep_root a⟩) ?_
  intro p x y eq hx step
  exact (B.climb step y).mpr (eq ▸ (B.climb step x).mp hx)

end Grown

end SimpleGraph.Contacts
