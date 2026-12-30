/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/

import MdsLean.Contacts.ForbiddenFigure
import MdsLean.Contacts.SideMinor

/-!
# The contractions displayed in Corollary 4.4

The indices in panels b and c start at one in the drawing and at zero in Lean.
The first two labels belong to the contracted edges. Labels 2 and 3 belong
to the ends of the thick edge. In panel b vertex v₄ is still present.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts


namespace Diagram.Minors

variable {k m : ℕ}

/-- The wavy edges u₁v₁ and u₂v₂, in either direction. -/
def wavy : Fin k ⊕ Fin 4 → Fin k ⊕ Fin 4 → Bool
  | .inl u, .inr v | .inr v, .inl u => decide (u.val < 2 ∧ u.val = v.val)
  | _, _ => false

/-- Each nonsingleton fiber is one edge. -/
theorem wave_parts {G : SimpleGraph (Fin k ⊕ Fin 4)} {path : Bool}
    (edges : ∀ i j, G.Adj i j ↔ Forbidden.drawn path i j = true)
    {f : Fin k ⊕ Fin 4 → Fin m} (onto : Function.Surjective f)
    (pairs : ∀ i j, i ≠ j ∧ f i = f j ↔ wavy i j = true) : Parts G f := by
  refine parts_of_propagate onto fun p i j same hi step => ?_
  by_cases eq : i = j
  · exact eq ▸ hi
  have wave := (pairs i j).mp ⟨eq, same⟩
  refine step i j same ((edges i j).mpr ?_) hi
  cases i <;> cases j <;> simp_all [wavy, Forbidden.drawn]

/-- Panel b has five labels. The last label is the unused vertex v₄. -/
def bip : Fin 3 ⊕ Fin 4 → Fin 5
  | .inl u => u.castLE (by decide)
  | .inr v => (#v[0, 1, 3, 4] : Vector (Fin 5) 4).get v

theorem bip_pairs : ∀ i j, i ≠ j ∧ bip i = bip j ↔ wavy i j = true := by decide +kernel

theorem bip_parts : Parts (completeBipartiteGraph (Fin 3) (Fin 4)) bip := by
  refine wave_parts Forbidden.first ?_ bip_pairs
  change ∀ a, ∃ i, bip i = a
  decide +kernel

/-- The thick edge u₃v₃ survives as the edge between 2 and 3. -/
theorem bip_thick :
    (completeBipartiteGraph (Fin 3) (Fin 4)).Adj (.inl 2) (.inr 2) ∧
    bip (.inl 2) = 2 ∧ bip (.inr 2) = 3 :=
  ⟨(Forbidden.first _ _).mpr rfl, rfl, rfl⟩

/-- Exactly one edge is missing on the five remaining vertices, namely v₃v₄. -/
theorem five (i j : Fin 5) :
    (shrink (completeBipartiteGraph (Fin 3) (Fin 4)) bip).Adj i j ↔
      i ≠ j ∧ ¬ (i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3) := by
  have check : ∀ a b : Fin 5,
      (a ≠ b ∧ ∃ x y, bip x = a ∧ bip y = b ∧ Forbidden.drawn false x y = true) ↔
        a ≠ b ∧ ¬ (a = 3 ∧ b = 4 ∨ a = 4 ∧ b = 3) := by decide +kernel
  change (i ≠ j ∧ ∃ x y, bip x = i ∧ bip y = j ∧
    (completeBipartiteGraph (Fin 3) (Fin 4)).Adj x y) ↔ _
  simp_rw [Forbidden.first]
  exact check i j

/-- Delete v₄. The two contracted edges and the two ends of u₃v₃ form K₄. -/
theorem bip_minor : (completeGraph (Fin 4)).IsMinor
    (completeBipartiteGraph (Fin 3) (Fin 4)) := by
  have quotient := Wagner.quotient_minor bip_parts
  refine IsMinor.trans (minor_of_map (φ := Fin.castSucc) (Fin.castSucc_injective _) ?_) quotient
  intro i j edge
  apply (five _ _).mpr
  refine ⟨fun h => edge.ne (Fin.castSucc_injective _ h), ?_⟩
  have end_ne : ∀ a : Fin 4, a.castSucc ≠ 4 := by decide +kernel
  rintro (⟨_, eq⟩ | ⟨eq, _⟩)
  · exact end_ne j eq
  · exact end_ne i eq

/-- In panel c each of the first two path vertices absorbs the corresponding uᵢ. -/
def fan : Fin 2 ⊕ Fin 4 → Fin 4
  | .inl u => u.castLE (by decide)
  | .inr v => v

theorem fan_pairs : ∀ i j, i ≠ j ∧ fan i = fan j ↔ wavy i j = true := by decide +kernel

theorem fan_parts : Parts (fanGraph 1 4) fan :=
  wave_parts (Forbidden.second (k := 1)) (fun v => ⟨.inr v, rfl⟩) fan_pairs

/-- The thick edge is now the last edge of the path. -/
theorem fan_thick : (fanGraph 1 4).Adj (.inr 2) (.inr 3) ∧
    fan (.inr 2) = 2 ∧ fan (.inr 3) = 3 :=
  ⟨(Forbidden.second (k := 1) _ _).mpr rfl, rfl, rfl⟩

/-- All four remaining vertices are pairwise adjacent. -/
theorem fan_four : shrink (fanGraph 1 4) fan = completeGraph (Fin 4) := by
  have check : ∀ a b : Fin 4,
      (a ≠ b ∧ ∃ x y, fan x = a ∧ fan y = b ∧ Forbidden.drawn true x y = true) ↔
        a ≠ b := by decide +kernel
  ext i j
  change (i ≠ j ∧ ∃ x y, fan x = i ∧ fan y = j ∧ (fanGraph 1 4).Adj x y) ↔ i ≠ j
  simp_rw [Forbidden.second]
  exact check i j

theorem fan_minor : (completeGraph (Fin 4)).IsMinor (fanGraph 1 4) := by
  rw [← fan_four]
  exact Wagner.quotient_minor fan_parts

end Diagram.Minors

end SimpleGraph.Contacts
