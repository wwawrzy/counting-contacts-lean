/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Projection
import MdsLean.Contacts.Estimates

/-!
# Functoriality of simple quotients and renaming a triangulation
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {G T : SimpleGraph V} {p : V → C}

theorem shrink_mono (h : G ≤ T) (p : V → C) : shrink G p ≤ shrink T p := by
  rintro a b ⟨hne, i, j, hi, hj, he⟩
  exact ⟨hne, i, j, hi, hj, h he⟩

theorem shrink_twice {W : Type*} {g : W → C} {π : V → W} (h : ∀ i, g (π i) = p i) :
    shrink T p ≤ shrink (shrink T π) g := by
  rintro a b ⟨hne, i, j, rfl, rfl, he⟩
  have hh : π i ≠ π j := fun e => hne ((h i).symm.trans ((congrArg g e).trans (h j)))
  exact ⟨hne, π i, π j, h i, h j, hh, i, j, rfl, rfl, he⟩

namespace Sphere

variable [Fintype V] (S : Sphere T)

theorem survives_of_injective (hp : Function.Injective p) {i j : V} (he : T.Adj i j) :
    S.survives p i j :=
  ⟨he, hp.ne he.ne, hp.ne (S.second he).ne, hp.ne (S.first he).ne.symm⟩

def renameData (hp : Function.Injective p) : Projection T p where
  S := S
  together h ne := (ne (hp h)).elim
  mate h _ e _ := (h.ne (hp e)).elim
  onto := by
    rintro u v ⟨_, i, j, hi, hj, he⟩
    exact ⟨i, j, S.survives_of_injective hp he, hi, hj⟩
  unique _ _ e e' := ⟨hp e, hp e'⟩

/-- Transport the rotation along a bijective vertex map. -/
def rename [Fintype C] (hp : Function.Bijective p) : Sphere (shrink T p) := by
  refine (S.renameData hp.1).sphere hp.2 ?_
  have h : ((rows (nbr T)).filter fun e => S.survives p e.1 e.2) = rows (nbr T) :=
    filter_true_of_mem fun _ he => S.survives_of_injective hp.1 (mem_nbr.mp (mem_rows.mp he))
  change ((rows (nbr T)).filter fun e => S.survives p e.1 e.2).card + 12 = _
  rw [h, card_rows, ← Fintype.card_congr (Equiv.ofBijective p hp)]
  exact S.size

end Sphere

end SimpleGraph.Contacts
