/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Flip

/-!
# Connectivity, links and Euler characteristic after a diagonal flip

At an endpoint of the old diagonal the link skips one position. At an
endpoint of the new diagonal it visits the new neighbour between two old
neighbours. In both cases the old cyclic order still propagates closure.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {x y i j k : V}

namespace Flip

variable (F : Flip T x y)

theorem connected : F.graph.Preconnected := by
  have move {i j} (h : T.Adj i j) : F.graph.Reachable i j := by
    by_cases hn : cut x y i j
    · have hxy := F.ax.symm.reachable.trans F.ay.reachable
      rcases hn with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]; exact hxy
      · rw [hi, hj]; exact hxy.symm
    · exact (F.retained h hn).reachable
  intro u v
  have hr := (reachable_iff_reflTransGen u v).mp (F.S.connected u v)
  induction hr with
  | refl => exact Reachable.rfl
  | tail _ he ih => exact ih.trans (move he)

/-- A predicate on a new link, extended to the omitted old neighbour. -/
def extend (p : V → Prop) (i j : V) : Prop :=
  if cut x y i j then p (F.S.next i j) else p j

theorem extend_step (p : V → Prop) (i j : V) (h : T.Adj i j)
    (hs : ∀ w, F.graph.Adj i w → p w → p (F.step i w))
    (hp : F.extend p i j) : F.extend p i (F.S.next i j) := by
  rcases F.classify h with ⟨h0, h1, h2⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ |
    ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rw [extend, if_neg h0] at hp
    rw [extend, if_neg (cut_swap.not.mpr h2)]
    exact (F.unchanged h rfl h1 h2) ▸ hs j (F.retained h h0) hp
  · subst i; subst j
    change F.extend p x F.a
    simp [extend, cut] at hp
    simpa [extend, cut, F.ya.ne.symm, F.edge.ne] using (show p F.a from hp)
  · subst i; subst j
    change F.extend p y F.b
    simp [extend, cut] at hp
    simpa [extend, cut, F.xb.ne.symm, F.edge.ne.symm] using (show p F.b from hp)
  · subst i; subst j
    rw [show F.S.next F.a x = y from F.S.back F.edge]
    simp [extend, cut, F.xa.ne.symm, F.ya.ne.symm] at hp ⊢
    have hb := hs x F.ax hp
    rw [F.step_ax] at hb
    simpa only [F.step_ab] using hs F.b F.added hb
  · subst i; subst j
    rw [show F.S.next F.b y = x from F.S.back F.edge.symm]
    simp [extend, cut, F.xb.ne.symm, F.yb.ne.symm] at hp ⊢
    have ha := hs y F.by_edge hp
    rw [F.step_by] at ha
    simpa only [F.step_ba] using hs F.a F.added.symm ha
  · subst i; subst j
    rw [show F.S.next y F.a = x from F.S.face F.edge]
    simp [extend, cut, F.xa.ne.symm, F.ya.ne.symm] at hp ⊢
    have hb := hs F.a F.ay.symm hp
    rw [F.step_ya] at hb
    exact hb
  · subst i; subst j
    rw [show F.S.next x F.b = y from F.S.face F.edge.symm]
    simp [extend, cut, F.xb.ne.symm, F.yb.ne.symm] at hp ⊢
    have ha := hs F.b F.bx.symm hp
    rw [F.step_xb] at ha
    exact ha

theorem around (i : V) (p : V → Prop) {j k : V} (hj : F.graph.Adj i j)
    (hk : F.graph.Adj i k) (hp : p j) (hs : ∀ w, F.graph.Adj i w → p w → p (F.step i w)) :
    p k := by
  have start : ∃ t, T.Adj i t ∧ F.extend p i t := by
    rcases hj with ⟨h, hn⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact ⟨j, h, by rwa [extend, if_neg hn]⟩
    · subst i; subst j
      have hh := hs _ F.added hp
      rw [F.step_ab] at hh
      exact ⟨y, F.ya.symm, by simp [extend, cut, F.xa.ne.symm, F.ya.ne.symm, hh]⟩
    · subst i; subst j
      have hh := hs _ F.added.symm hp
      rw [F.step_ba] at hh
      exact ⟨x, F.xb.symm, by simp [extend, cut, F.xb.ne.symm, F.yb.ne.symm, hh]⟩
  obtain ⟨t, ht, hpt⟩ := start
  have all (w) (h : T.Adj i w) : F.extend p i w :=
    F.S.around i (F.extend p i) ht h hpt (fun z hz => F.extend_step p i z hz hs)
  rcases hk with ⟨h, hn⟩ | ⟨hi,hk⟩ | ⟨hi,hk⟩
  · simpa only [extend, if_neg hn] using all _ h
  · subst i; subst k
    have hh := all _ F.xa.symm
    simp [extend, cut, F.xa.ne.symm, F.ya.ne.symm] at hh
    simpa only [F.step_ax] using hs x F.ax hh
  · subst i; subst k
    have hh := all _ F.yb.symm
    simp [extend, cut, F.xb.ne.symm, F.yb.ne.symm] at hh
    simpa only [F.step_by] using hs y F.by_edge hh

end Flip

namespace Flip

variable (F : Flip T x y)

/-- Both orientations of one edge are replaced by both orientations of another. -/
theorem size : (∑ i, (nbr F.graph i).card) + 12 = 6 * Fintype.card V := by
  have eq : insert (x,y) (insert (y,x) (rows (nbr F.graph))) =
      insert (F.a,F.b) (insert (F.b,F.a) (rows (nbr T))) := by
    ext ⟨i,j⟩
    simp only [mem_insert, Prod.mk.injEq, mem_rows, mem_nbr, graph, cut]
    have h1 : i = x ∧ j = y → T.Adj i j := fun h => by rw [h.1, h.2]; exact F.edge
    have h2 : i = y ∧ j = x → T.Adj i j := fun h => by rw [h.1, h.2]; exact F.edge.symm
    tauto
  have hn : ¬ F.graph.Adj x y := by
    rintro (⟨_, h⟩ | h)
    · exact h (.inl ⟨rfl, rfl⟩)
    · exact F.no_added F.edge h
  have hn' : ¬ F.graph.Adj y x := fun h => hn h.symm
  have hab : ¬ T.Adj F.b F.a := fun h => F.new_edge h.symm
  have hc := congrArg Finset.card eq
  rw [card_insert_of_notMem (by simp [F.edge.ne, hn]), card_insert_of_notMem (by simp [hn']),
      card_insert_of_notMem (by simp [F.ab, F.new_edge]), card_insert_of_notMem (by simp [hab]),
      card_rows, card_rows] at hc
  have := F.S.size
  omega

/-- A legal flip preserves a simple oriented triangulation of the sphere. -/
def sphere : Sphere F.graph where
  next := F.step
  first := F.first
  second h := (F.face_rule h).1
  face h := (F.face_rule h).2
  around := F.around
  connected := F.connected
  size := F.size

end Flip

end SimpleGraph.Contacts
