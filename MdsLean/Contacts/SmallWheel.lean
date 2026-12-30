/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.WheelPattern
import MdsLean.Contacts.OuterCycle

/-!
# The second wheel, before and after removing the selected edge

The two disks have disjoint vertex sets. On the right, label the
center 0, the rim 1 through 5, and the outer cycle 6 through 10.
The dashed edge is 6–7 and the third vertex of its triangle is 1.
The auxiliary vertex 11 is outside the disk.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace WheelChain.SmallWheel

open WheelPatch

/-- The selected edge of the second outer cycle. -/
def chosen : Bisect Layers.valid12.graph 6 7 where
  S := Layers.valid12.sphere
  edge := by change (7 : Fin 12) ∈ Layers.layers12 6; decide
  diff := by
    change RingCode.next Layers.layers12 6 7 ≠ RingCode.next Layers.layers12 7 6
    decide

theorem exterior : chosen.a = 11 := by
  change RingCode.next Layers.layers12 6 7 = 11
  decide

theorem third : chosen.b = 1 := by
  change RingCode.next Layers.layers12 7 6 = 1
  decide

/-- Two new vertices p and s come first. The remaining eleven are
the vertices of the small wheel and its outer cycle. -/
def index (i : Fin 11) : Fin 13 :=
  (#v[7, 2, 3, 4, 5, 6, 12, 8, 9, 10, 11] : Vector (Fin 13) 11).get i

def placed (i : Fin 11) : Nodes := added (index i)

theorem injective : Function.Injective placed := by
  have check : ∀ i j, (placed i).val = (placed j).val → i = j := by decide +kernel
  exact fun i j h => check i j (congrArg Subtype.val h)

theorem split (i : Fin 13) : i = 0 ∨ i = 1 ∨ ∃ j, index j = i :=
  (by decide : ∀ a : Fin 13, a = 0 ∨ a = 1 ∨ ∃ j, index j = a) i

theorem apart (i : Fin 11) : added 0 ≠ placed i ∧ added 1 ≠ placed i := by
  have check : ∀ j, (added 0).val ≠ (placed j).val ∧ (added 1).val ≠ (placed j).val := by
    decide
  exact ⟨fun h => (check i).1 (congrArg Subtype.val h),
    fun h => (check i).2 (congrArg Subtype.val h)⟩

/-- The right side really is the original wheel with edge 6–7 removed. -/
theorem removed (i j : Fin 11) :
    graph.Adj (placed i) (placed j) ↔
      Layers.valid12.graph.Adj i.castSucc j.castSucc ∧
        ¬ ((i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)) := by
  have check : ∀ a b : Fin 11, (placed b).val ∈ rings (placed a).val ↔
      b.castSucc ∈ Layers.layers12 a.castSucc ∧
        ¬ ((a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6)) := by decide +kernel
  exact check i j

theorem boundary (i : Fin 11) :
    graph.Adj (site 1) (placed i) ↔ Layers.valid12.graph.Adj 11 i.castSucc := by
  have check : ∀ a : Fin 11, (placed a).val ∈ rings (site 1).val ↔
      a.castSucc ∈ Layers.layers12 11 := by decide
  exact check i

theorem outer (i : Fin 11) : Layers.valid12.graph.Adj 11 i.castSucc ↔ 6 ≤ i.val :=
  (by decide : ∀ a : Fin 11, a.castSucc ∈ Layers.layers12 11 ↔ 6 ≤ a.val) i

theorem gained (i : Fin 11) : index i = 2 ↔ i = 1 :=
  (by decide : ∀ j, index j = 2 ↔ j = 1) i

/-- Exactly one edge crosses directly from the first disk to the second.
The other connections are through p and s. -/
theorem across (i : Fin 11) (k : Fin 4) (hk : k ≠ 1) :
    graph.Adj (site k) (placed i) ↔ k = 3 ∧ i = 1 := by
  have check : ∀ a j, j ≠ 1 → ((placed a).val ∈ rings (site j).val ↔ j = 3 ∧ a = 1) := by
    decide +kernel
  exact check i k hk

theorem five (i : Fin 12) : (nbr Layers.valid12.graph i).card = 5 := by
  rw [Layers.valid12.degree]
  exact (by decide : ∀ a, (Layers.layers12 a).length = 5) i

/-- The drawing of the right-hand disk before we remove the dashed edge. -/
theorem wheel : SurroundedWheel Layers.valid12.sphere 0 11 5 := by
  have H := WheelStrip.initial_layers
  have n : Fintype.card (Fin 12) = 2 * 5 + 2 := Fintype.card_fin _
  have clean := H.rim Layers.valid12.sphere (by omega) (fun i _ => five i)
  refine ⟨n, H, H.cover (by decide) n (five 0) (five 11), clean,
    H.swap.rim _ (by omega) (fun i _ => five i), ?_, ?_⟩
  · exact H.edge_bijection _ (by decide) (by decide) n (five 0) (five 11)
      (fun i _ => five i) clean
  intro i
  rw [ite_self, five]

theorem degrees (i : Fin 11) :
    before Layers.valid12.graph 11 i.castSucc = if 6 ≤ i.val then 4 else 5 := by
  split
  next h =>
    have r := on_cycle ((outer i).mpr h)
    rw [five] at r
    omega
  next h => rw [inside (mt (outer i).mp h), five]

end WheelChain.SmallWheel

end SimpleGraph.Contacts
