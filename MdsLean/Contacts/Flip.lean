/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Separation

/-!
# A diagonal flip in a triangulated sphere

Replace xy by the opposite diagonal ab, where a and b are the two third
vertices. We specify the new rotation by its changed darts and keep all
other successors. The two replacement triangles have oriented boundaries
(a,x,b) and (b,y,a).
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {x y i j k : V}

/-- Data for a legal diagonal flip. -/
structure Flip (T : SimpleGraph V) (x y : V) where
  S : Sphere T
  edge : T.Adj x y
  diff : S.next x y ≠ S.next y x
  fresh : ¬ T.Adj (S.next x y) (S.next y x)

namespace Flip

variable (F : Flip T x y)

def a : V := F.S.next x y
def b : V := F.S.next y x

theorem xa : T.Adj x F.a := F.S.first F.edge
theorem ya : T.Adj y F.a := F.S.second F.edge
theorem xb : T.Adj x F.b := F.S.second F.edge.symm
theorem yb : T.Adj y F.b := F.S.first F.edge.symm
theorem ab : F.a ≠ F.b := F.diff
theorem new_edge : ¬ T.Adj F.a F.b := F.fresh

/-- Either orientation of the removed diagonal. -/
def cut (x y i j : V) : Prop := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

omit [Fintype V] in
theorem cut_swap : cut x y i j ↔ cut x y j i := by
  simp only [cut]
  tauto

def graph : SimpleGraph V where
  Adj i j := (T.Adj i j ∧ ¬ cut x y i j) ∨ cut F.a F.b i j
  symm := by
    intro i j h
    rw [cut_swap (i := j) (j := i), cut_swap (x := F.a) (i := j) (j := i)]
    exact h.imp_left fun ht => ⟨ht.1.symm, ht.2⟩
  loopless := by
    constructor
    rintro u (h | ⟨rfl, e⟩ | ⟨rfl, e⟩)
    · exact T.irrefl h.1
    · exact F.ab e
    · exact F.ab e.symm

/-- Successor on the four modified links. -/
def step (i j : V) : V :=
  if i = F.a ∧ j = F.b then y else if i = F.b ∧ j = F.a then x else
    let k := F.S.next i j
    if (j = x ∧ k = y) ∨ (k = x ∧ i = y) then F.b
    else if (j = y ∧ k = x) ∨ (k = y ∧ i = x) then F.a else k

theorem retained (h : T.Adj i j) (hn : ¬ cut x y i j) : F.graph.Adj i j :=
  .inl ⟨h, hn⟩

theorem no_added (h : T.Adj i j) : ¬ cut F.a F.b i j := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact F.new_edge h
  · exact F.new_edge h.symm

theorem unchanged (h : T.Adj i j) (e : F.S.next i j = k)
    (hj : ¬ cut x y j k) (hk : ¬ cut x y k i) : F.step i j = k := by
  have ha := F.no_added h
  unfold cut at *
  unfold step
  rw [if_neg (fun h => ha (.inl h)), if_neg (fun h => ha (.inr h))]
  simp only [e]
  rw [if_neg, if_neg] <;> tauto

theorem ax : F.graph.Adj F.a x := F.retained F.xa.symm (by
  simp [cut, F.xa.ne.symm, F.ya.ne.symm])
theorem bx : F.graph.Adj F.b x := F.retained F.xb.symm (by
  simp [cut, F.xb.ne.symm, F.yb.ne.symm])
theorem ay : F.graph.Adj F.a y := F.retained F.ya.symm (by
  simp [cut, F.xa.ne.symm, F.ya.ne.symm])
theorem by_edge : F.graph.Adj F.b y := F.retained F.yb.symm (by
  simp [cut, F.xb.ne.symm, F.yb.ne.symm])
theorem added : F.graph.Adj F.a F.b := .inr (.inl ⟨rfl, rfl⟩)

theorem step_ax : F.step F.a x = F.b := by
  have h : F.S.next F.a x = y := F.S.back F.edge
  simp [step, h, F.xb.ne, F.ab]

theorem step_xb : F.step x F.b = F.a := by
  have h : F.S.next x F.b = y := F.S.face F.edge.symm
  simp [step, h, F.xa.ne, F.xb.ne, F.xb.ne.symm, F.edge.ne]

theorem step_ba : F.step F.b F.a = x := by simp [step, F.ab.symm]

theorem step_by : F.step F.b y = F.a := by
  have h : F.S.next F.b y = x := F.S.back F.edge.symm
  simp [step, h, F.ya.ne, F.ab.symm, F.edge.ne.symm, F.yb.ne.symm]

theorem step_ya : F.step y F.a = F.b := by
  have h : F.S.next y F.a = x := F.S.face F.edge
  simp [step, h, F.ya.ne, F.yb.ne]

theorem step_ab : F.step F.a F.b = y := by simp [step]

end Flip

namespace Flip

variable (F : Flip T x y)

/-- Classify an old dart by whether its face is one of the two removed faces. -/
theorem classifyCut (S : Sphere T) (x y : V) (h : T.Adj i j) :
    (¬ cut x y i j ∧ ¬ cut x y j (S.next i j) ∧ ¬ cut x y (S.next i j) i) ∨
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) ∨ (i = S.next x y ∧ j = x) ∨
    (i = S.next y x ∧ j = y) ∨ (i = y ∧ j = S.next x y) ∨ (i = x ∧ j = S.next y x) := by
  by_cases h1 : cut x y i j
  · exact .inr (h1.imp_right Or.inl)
  by_cases h2 : cut x y j (S.next i j)
  · have hh := S.face h
    rcases h2 with ⟨hj, he⟩ | ⟨hj, he⟩
    · rw [he, hj] at hh
      exact .inr (.inr (.inr (.inl ⟨hh.symm, hj⟩)))
    · rw [he, hj] at hh
      exact .inr (.inr (.inr (.inr (.inl ⟨hh.symm, hj⟩))))
  by_cases h3 : cut x y (S.next i j) i
  · have hh := S.back h
    rcases h3 with ⟨he, hi⟩ | ⟨he, hi⟩
    · rw [he, hi] at hh
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hi, hh.symm⟩)))))
    · rw [he, hi] at hh
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hi, hh.symm⟩)))))
  exact .inl ⟨h1, h2, h3⟩

/-- Classify an old dart by whether its face is one of the two removed faces. -/
theorem classify (h : T.Adj i j) :
    (¬ cut x y i j ∧ ¬ cut x y j (F.S.next i j) ∧ ¬ cut x y (F.S.next i j) i) ∨
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) ∨ (i = F.a ∧ j = x) ∨
    (i = F.b ∧ j = y) ∨ (i = y ∧ j = F.a) ∨ (i = x ∧ j = F.b) :=
  classifyCut F.S x y h

theorem face_rule (h : F.graph.Adj i j) :
    F.graph.Adj j (F.step i j) ∧ F.step j (F.step i j) = i := by
  rcases h with ⟨he, hn⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rcases F.classify he with ⟨_, h1, h2⟩ | hh | hh | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [F.unchanged he rfl h1 h2]
      exact ⟨F.retained (F.S.second he) h1, F.unchanged (F.S.second he) (F.S.face he) h2 hn⟩
    · exact (hn (.inl hh)).elim
    · exact (hn (.inr hh)).elim
    · rw [hi, hj, F.step_ax]; exact ⟨F.bx.symm, F.step_xb⟩
    · rw [hi, hj, F.step_by]; exact ⟨F.ay.symm, F.step_ya⟩
    · rw [hi, hj, F.step_ya]; exact ⟨F.added, F.step_ab⟩
    · rw [hi, hj, F.step_xb]; exact ⟨F.added.symm, F.step_ba⟩
  · rw [hi, hj, F.step_ab]; exact ⟨F.by_edge, F.step_by⟩
  · rw [hi, hj, F.step_ba]; exact ⟨F.ax, F.step_ax⟩

theorem first (h : F.graph.Adj i j) : F.graph.Adj i (F.step i j) := by
  obtain ⟨ha, he⟩ := F.face_rule h
  have hh := (F.face_rule ha).1
  rwa [he, adj_comm] at hh

end Flip

end SimpleGraph.Contacts
