/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Belt
import MdsLean.Contacts.FillFaces

/-!
# Arithmetic progressions of examples

The first pair of parameters records the number of vertices and the
number reaching the threshold. The last pair gives the change in one
period. Extra vertices need not belong to a complete period.
-/

open Finset
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

/-- Singleton examples with any number of repetitions of a fixed belt. -/
def Progression (r q a u v : ℕ) : Prop :=
  ∀ t : ℕ, SingleHigh r (q + t * u) (a + t * v)

variable {r q a b w h u v m : ℕ} [NeZero m] {P : Fin m → ℕ}

/-- Repeating the belt before closing the tube. -/
theorem Cap.progression (L : Cap r true P w a) (R : Cap r false (complement r P) h b)
    (B : Belt r P P u v) : Progression r (w + h + m) (a + m + b) u v := by
  intro t
  have E := (L.repeat_belt B t).join R
  rwa [show w + t * u + h + m = w + h + m + t * u by omega,
    show a + t * v + m + b = a + m + b + t * v by omega] at E

/-- After taking all full periods, add the remaining singletons. -/
theorem Progression.pad (L : Progression r w a u v)
    (t : ℕ) (hw : 3 ≤ w) (hq : w + t * u ≤ q) (hb : b = a + t * v) :
    SingleHigh r q b := by
  rw [hb]
  exact (L t).pad (by omega) hq

end SimpleGraph.Contacts
