/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RimOrder

/-!
# From a sphere with a chordless link to a disk

The neighbours of the centre are reachable from one another around the
link. Any path using the centre can therefore be replaced by one avoiding
it. This gives the connectivity required by the disk construction.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {o : V}

namespace Sphere

variable (S : Sphere T)

/-- Use the opposite global orientation. -/
def reflect : Sphere T where
  next i j := S.next j i
  first h := S.second h.symm
  second h := S.first h.symm
  face h := S.back h.symm
  around := by
    intro i p j k hj hk hp hs
    by_contra hn
    refine (S.around i (fun v => ¬ p v) hk hj hn ?_) hp
    intro w hw h he
    have hh := hs _ (S.first hw) he
    rw [S.back hw] at hh
    exact h hh
  connected := S.connected
  size := S.size

end Sphere

namespace Puncture

variable (S : Sphere T)

include S in
theorem connected (h : (rim T o).Nonempty) : (graph T o).Preconnected := by
  obtain ⟨a,ha⟩ := h
  have boundary (v : V) (hv : T.Adj o v) (i : Rest o) (hi : i.val = v) :
      (graph T o).Reachable a i := by
    let p : V → Prop := fun w => ∀ j : Rest o, j.val = w → (graph T o).Reachable a j
    have h0 : p a.val := by
      intro j hj
      rw [Subtype.ext hj]
    have h1 : p v := by
      refine S.around o p (mem.mp ha) hv h0 ?_
      intro w hw hp j hj
      have hh := hp ⟨w,hw.ne.symm⟩ rfl
      refine hh.trans (SimpleGraph.Adj.reachable ?_)
      rw [adj,hj]
      exact S.second hw
    exact h1 i hi
  have all (i : Rest o) : (graph T o).Reachable a i := by
    have step {v : V} (hv : T.Reachable o v) : ∀ j : Rest o, j.val = v →
        (graph T o).Reachable a j := by
      have hr := (reachable_iff_reflTransGen o v).mp hv
      clear hv
      induction hr with
      | refl => exact fun j hj => (j.property hj).elim
      | @tail w z _ he ih =>
        intro j hj
        by_cases hw : w = o
        · subst w
          exact boundary _ he _ hj
        · refine (ih ⟨w,hw⟩ rfl).trans (SimpleGraph.Adj.reachable ?_)
          rw [adj,hj]
          exact he
    exact step (S.connected o _) i rfl
  exact fun i j => (all i).symm.trans (all j)

/-- No two nonconsecutive neighbours of the centre are adjacent. -/
def Clean (S : Sphere T) (o : V) : Prop :=
  ∀ i j, T.Adj o i → T.Adj o j → T.Adj i j → j = S.next o i ∨ j = S.next i o

theorem Clean.reflect (h : Clean S o) : Clean S.reflect o :=
  fun i j hi hj he => (h i j hi hj he).symm

/-- Deleting the centre and retaining the rest of the rotation. -/
def disk (S : Sphere T) (o : V) (hn : 4 ≤ Fintype.card V) (hc : Clean S o) : Disk (graph T o) :=
  have h : (rim T o).Nonempty := card_pos.mp (by rw [length]; have := S.min_three hn o; omega)
  { rim := rim T o
    nonempty := h
    fw := fw S
    bw := bw S
    forward := forward S
    backward := backward S
    bw_fw := bw_fw S
    fw_bw := fw_bw S
    diff := diff S hn
    fw_adj := fw_adj S
    chordless := by
      intro i j hi hj he
      rcases hc _ _ (mem.mp hi) (mem.mp hj) (adj.mp he) with h1|h1
      · exact .inl (Subtype.ext (h1.trans (val_fw S hi).symm))
      · exact .inr (Subtype.ext (h1.trans (val_bw S hi).symm))
    step := step S
    turn := turn S
    triangle := triangle S
    around := around S
    connected := connected S h
    size := size S o }

end Puncture

end SimpleGraph.Contacts
