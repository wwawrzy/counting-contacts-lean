/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Puncture

/-!
# Rotation after deletion of a cone point

At each boundary vertex, a single missing neighbour is skipped.
Away from it the old triangular faces and cyclic orders are unchanged.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Puncture

variable {o v : V} {i j : Rest o}

/-- Interpret a vertex in the punctured graph, giving a fallback at o. -/
def keep (i : Rest o) (v : V) : Rest o := if h : v = o then i else ⟨v,h⟩

theorem val_keep (i : Rest o) (h : v ≠ o) : (keep i v).val = v := by
  simp [keep,h]

@[simp] theorem keep_val (i j : Rest o) : keep i j.val = j := by
  exact Subtype.ext (val_keep i j.property)

@[simp] theorem keep_centre (i : Rest o) : keep i o = i := by simp [keep]

variable [Fintype V] {T : SimpleGraph V} (S : Sphere T)

def fw (S : Sphere T) (i : Rest o) := keep i (S.next o i.val)
def bw (S : Sphere T) (i : Rest o) := keep i (S.next i.val o)
def step (S : Sphere T) (i j : Rest o) := keep (bw S i) (S.next i.val j.val)

theorem val_fw (hi : i ∈ rim T o) : (fw S i).val = S.next o i.val :=
  val_keep i (S.first (mem.mp hi)).ne.symm

theorem val_bw (hi : i ∈ rim T o) : (bw S i).val = S.next i.val o :=
  val_keep i (S.second (mem.mp hi).symm).ne.symm

theorem forward (hi : i ∈ rim T o) : fw S i ∈ rim T o := by
  rw [mem,val_fw S hi]
  exact S.first (mem.mp hi)

theorem backward (hi : i ∈ rim T o) : bw S i ∈ rim T o := by
  rw [mem,val_bw S hi]
  exact S.second (mem.mp hi).symm

theorem bw_fw (hi : i ∈ rim T o) : bw S (fw S i) = i := by
  apply Subtype.ext
  rw [val_bw S (forward S hi),val_fw S hi,S.back (mem.mp hi)]

theorem fw_bw (hi : i ∈ rim T o) : fw S (bw S i) = i := by
  apply Subtype.ext
  rw [val_fw S (backward S hi),val_bw S hi,S.face (mem.mp hi).symm]

theorem fw_adj (hi : i ∈ rim T o) : (graph T o).Adj i (fw S i) := by
  rw [adj,val_fw S hi]
  exact S.second (mem.mp hi)

theorem diff (hn : 4 ≤ Fintype.card V) (hi : i ∈ rim T o) : fw S i ≠ bw S i := by
  intro h
  have hh := congrArg Subtype.val h
  rw [val_fw S hi,val_bw S hi] at hh
  exact S.distinct hn (mem.mp hi) hh

theorem turn (hi : i ∈ rim T o) : step S i (fw S i) = bw S i := by
  rw [step,val_fw S hi,S.face (mem.mp hi),keep_centre]

theorem outside (he : (graph T o).Adj i j) :
    S.next i.val j.val = o ↔ i ∈ rim T o ∧ j = fw S i := by
  constructor
  · intro h
    have hh := (S.first (adj.mp he)).symm
    rw [h] at hh
    have ht := S.back (adj.mp he)
    rw [h] at ht
    exact ⟨mem.mpr hh,Subtype.ext (ht.symm.trans (val_fw S (mem.mpr hh)).symm)⟩
  · rintro ⟨hi,rfl⟩
    rw [val_fw S hi,S.face (mem.mp hi)]

theorem triangle (he : (graph T o).Adj i j) (hn : ¬ (i ∈ rim T o ∧ j = fw S i)) :
    (graph T o).Adj j (step S i j) ∧ step S j (step S i j) = i ∧
      ¬ (j ∈ rim T o ∧ step S i j = fw S j) := by
  have hv : (step S i j).val = S.next i.val j.val := val_keep _ (mt (outside S he).mp hn)
  have ht : (graph T o).Adj j (step S i j) := by
    rw [adj,hv]
    exact S.second (adj.mp he)
  have hh : S.next j.val (step S i j).val = i.val := hv.symm ▸ S.face (adj.mp he)
  refine ⟨ht,?_,fun h => i.property (hh.symm.trans ((outside S ht).mpr h))⟩
  rw [step,hh,keep_val]

theorem around (i : Rest o) (p : Rest o → Prop) {j k : Rest o}
    (hj : (graph T o).Adj i j) (hk : (graph T o).Adj i k)
    (hp : p j) (hs : ∀ w, (graph T o).Adj i w → p w → p (step S i w)) : p k := by
  have hh : p (keep (bw S i) k.val) := by
    refine S.around i.val (fun v => p (keep (bw S i) v)) (adj.mp hj) (adj.mp hk)
      (by simpa) ?_
    intro w hw h
    by_cases hw' : w = o
    · subst w
      rw [keep_centre] at h
      have hb := val_bw S (mem.mpr hw.symm : i ∈ rim T o)
      rw [← hb,keep_val]
      exact h
    · let u : Rest o := ⟨w,hw'⟩
      have hu : keep (bw S i) w = u := keep_val _ u
      rw [hu] at h
      exact hs u hw h
  rwa [keep_val] at hh

end Puncture

end SimpleGraph.Contacts
