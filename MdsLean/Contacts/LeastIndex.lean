/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.Coefficients
import MdsLean.Contacts.RealClasses

/-!
# Corollary 4.4 for all three statements of Theorem 1.4

The three sets of admissible coefficients have the same least
element. In the first two statements the constants may be real.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


/-- The coefficient s is the minimum separately in a), b) and c). -/
def LeastIndex (F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop) (s : ℕ) : Prop :=
  IsLeast {u | RealLinear F u} s ∧
  IsLeast {u | RealFew F u} s ∧
  IsLeast {u | WithoutBoth F u} s

/-- By Theorem 1.4, the same numbers satisfy a), b) and c).
It therefore suffices to find the least s for c). -/
theorem least_index {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) {s : ℕ} (H : IsLeast {u | WithoutBoth F u} s) :
    LeastIndex F s := by
  have same (u : ℕ) := real_closed_classes hF u
  have a (u : ℕ) : RealLinear F u ↔ WithoutBoth F u := (same u).out 0 2
  have b (u : ℕ) : RealFew F u ↔ WithoutBoth F u := (same u).out 1 2
  exact ⟨⟨(a s).mpr H.1, fun {u} h => H.2 ((a u).mp h)⟩,
    ⟨(b s).mpr H.1, fun {u} h => H.2 ((b u).mp h)⟩, H⟩

/-- Apply the reduction to c) first to the planar graphs, then to
a proper class, and finally to the class excluding a complete minor. -/
theorem least_in_classes {F : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
    (hF : MinorClosed F) (h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ F V G) :
    (∃ s, LeastIndex F s) ∧ LeastIndex (fun _ _ G => G.IsPlanar) 2 ∧
      ∀ t : ℕ, 3 ≤ t → LeastIndex (fun _ _ G => G.IsKMinorFree t) (t - 3) := by
  have use_c {C : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop}
      (closed : MinorClosed C) {s : ℕ} (H : IsLeast {u | WithoutBoth C u} s) :=
    least_index closed H
  have planar := use_c planar_minorClosed planar_without
  obtain ⟨s, hs⟩ := smallest_without hF h
  have general := use_c hF hs
  refine ⟨⟨s, general⟩, planar, ?_⟩
  intro t ht
  have minor := use_c (minorClosed_complete (t - 3 + 3)) (minor_without (t - 3))
  rwa [Nat.sub_add_cancel ht] at minor

end SimpleGraph.Contacts
