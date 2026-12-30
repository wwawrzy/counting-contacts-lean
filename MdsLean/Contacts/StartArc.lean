/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ArcCount

/-!
# Choosing the common endpoint of the intervals

When x already has a predecessor in its part, start immediately after
the predecessor. For a singleton x any prescribed neighbour can serve as
the first endpoint. Insertion gives an arc initially meeting at most two labels.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {f : V → C} {x b : V}

namespace Tile

/-- At x the chosen face has two foreign corners, with y just after
any existing path edge. The two foreign labels need not be distinct. -/
structure Ready (A : Tile T) (f : V → C) : Prop where
  fy : f A.y ≠ f A.x
  fz : f A.z ≠ f A.x
  prev : ∀ i, T.Adj A.x i → f i = f A.x → A.S.next A.x i = A.y

variable {A : Tile T} (h : A.Ready f)

include h in
theorem Ready.only : ∀ i ∈ A.corners, f i = f A.x → i = A.x := by
  intro i hi he
  rcases A.mem.mp hi with rfl | rfl | rfl
  · rfl
  · exact (h.fy he).elim
  · exact (h.fz he).elim

theorem single_ready (A : Tile T) (hs : ∀ i, f i = f A.x → i = A.x) : A.Ready f :=
  ⟨fun e => A.edge.ne (hs _ e).symm, fun e => A.xz.ne (hs _ e).symm,
    fun _ hi e => (hi.ne (hs _ e).symm).elim⟩

/-- Insert the new endpoint into the chosen face. -/
def Ready.seed (h : A.Ready f) :
    Slide (fan T A.corners) (repeatAt f A.x) (some A.x) none where
  S := A.insertSphere
  edge := A.cx
  same := rfl
  apart := by
    change some (A.bw A.x) ≠ some (A.fw A.x)
    simp [A.yz.ne.symm]
  clean := by
    rintro (_|i) hi hj
    · exact (show False from hj).elim
    · change some i = some (A.bw A.x) ∨ some i = some (A.fw A.x)
      rw [A.bw_x,A.fw_x]
      rcases A.mem.mp hj with rfl | rfl | rfl
      · exact (T.irrefl (fan_some.mp hi)).elim
      · exact .inr rfl
      · exact .inl rfl
  outer := by
    rintro (_|i) hi hn he
    · exact (show False from hi).elim
    · exact hn (congrArg some (h.only _ hi he))
  prior := by
    rintro (_|i) hi hn he
    · exact (hn rfl).elim
    have ns : ¬ A.side A.x i := by
      intro hh
      have hh' := hh.2.trans A.fw_x
      exact h.fy ((congrArg f hh'.symm).trans he)
    change A.step (some A.x) (some i) = some (A.fw A.x)
    rw [A.retained ns, A.fw_x, h.prev i hi he]

theorem Ready.base : h.seed.b = some A.y := congrArg some A.fw_x

theorem Ready.other : h.seed.S.next h.seed.b (some A.x) = some (A.S.next A.y A.x) := by
  rw [h.base]
  exact A.retained fun hh => A.xz.ne (hh.2.trans A.fw_y)

theorem new_at_most_two (A : Tile T) (f : V → C) :
    k (fan T A.corners) (repeatAt f A.x) none ≤ 2 := by
  refine (card_le_card (t := {f A.y, f A.z}) ?_).trans card_le_two
  intro c hc
  obtain ⟨hn,(_|i),hi,rfl⟩ := mem_foreign.mp hc
  · exact (show False from hi).elim
  · change f i ∈ _
    rcases A.mem.mp hi with rfl | rfl | rfl
    · exact (hn rfl).elim
    · simp
    · simp

theorem old_labels (A : Tile T) (f : V → C) (i : V) :
    foreign (fan T A.corners) (repeatAt f A.x) (some i) = foreign T f i := by
  ext c
  rw [mem_foreign, mem_foreign]
  constructor
  · rintro ⟨hn,(_|j),hj,rfl⟩
    · refine ⟨hn,A.x,?_,rfl⟩
      rcases A.mem.mp hj with rfl | rfl | rfl
      · exact (hn rfl).elim
      · exact A.edge.symm
      · exact A.xz.symm
    · exact ⟨hn,j,hj,rfl⟩
  · rintro ⟨hn,j,hj,rfl⟩
    exact ⟨hn,some j,hj,rfl⟩

theorem all_labels (A : Tile T) (f : V → C) :
    joint (fan T A.corners) (repeatAt f A.x) (some A.x) none = foreign T f A.x := by
  rw [joint,A.old_labels]
  apply union_eq_left.mpr
  intro c hc
  obtain ⟨hn,(_|i),hi,rfl⟩ := mem_foreign.mp hc
  · exact (show False from hi).elim
  refine mem_foreign.mpr ⟨hn,i,?_,rfl⟩
  rcases A.mem.mp hi with rfl | rfl | rfl
  · exact (hn rfl).elim
  · exact A.edge
  · exact A.xz

end Tile

theorem PathEnd.start (e : PathEnd T f x) (S : Sphere T) (hk : 3 ≤ k T f x) :
    ∃ (b : V) (hb : T.Adj x b), (Tile.mk S x b hb).Ready f := by
  have hn : 4 ≤ Fintype.card V := by
    have h1 := k_le_nbr T f x
    have h2 := card_le_univ (insert x (nbr T x))
    rw [card_insert_of_notMem (by simp)] at h2
    omega
  by_cases hm : ∃ p, T.Adj x p ∧ f p = f x
  · obtain ⟨p,hp,he⟩ := hm
    have hb := S.first hp
    refine ⟨_,hb, ?_, ?_,fun i hi h => congrArg (S.next x) (e i p hi hp h he)⟩
    · exact fun h => (S.second hp).ne (e p _ hp hb he h)
    · intro h
      have hh : S.next x (S.next x p) = p := e _ p (S.first hb) hp h he
      exact S.distinct hn hp (S.next_inj hb (S.second hp.symm) (hh.trans (S.face hp.symm).symm))
  · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b,hb⟩ := S.connected.exists_adj_of_nontrivial x
    exact ⟨b,hb,fun h => hm ⟨b,hb,h⟩,fun h => hm ⟨_,S.first hb,h⟩,
      fun i hi h => (hm ⟨i,hi,h⟩).elim⟩

end SimpleGraph.Contacts
