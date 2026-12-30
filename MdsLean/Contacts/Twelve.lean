/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.PathCube
import MdsLean.Contacts.Boost

/-!
# Endpoint corrections for the path cube

Filling all faces doubles the original degrees. At either end six
insertions along old edges cover deficits 6, 4 and 2. This is the
first part of West and Will's construction for thresholds at least 12.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace West

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : cube n ≤ G)
include h

theorem along {a b : ℕ} (hab : a < b) (hb : b < n) (hd : b ≤ a + 3) (m : ℕ) :
    Boost G m (fun i => if i.val = a ∨ i.val = b then m else 0) := by
  let x : Fin n := ⟨a,hab.trans hb⟩
  let y : Fin n := ⟨b,hb⟩
  have he : G.Adj x y := h ⟨fun e => hab.ne (congrArg Fin.val e),
    by change a ≤ b + 3; omega,hd⟩
  apply (Boost.repeat_edge he m).lower
  intro i
  simp only [Fin.ext_iff,x,y,le_refl]

theorem left_end (hn : 3 ≤ n) : Boost G 6 (fun i => 2 * (3 - i.val)) := by
  have h1 := along h (show 0 < 1 by decide) (by omega) (by omega) 4
  have h2 := along h (show 0 < 2 by decide) (by omega) (by omega) 2
  exact (h1.add h2).lower fun i => by split_ifs <;> omega

theorem right_end (hn : 3 ≤ n) : Boost G 6 (fun i => 2 * (i.val + 4 - n)) := by
  have h1 := along h (show n - 2 < n - 1 by omega) (by omega) (by omega) 4
  have h2 := along h (show n - 3 < n - 1 by omega) (by omega) (by omega) 2
  exact (h1.add h2).lower fun i => by split_ifs <;> omega

theorem twelve (S : Sphere G) (hn : 3 ≤ n) : Expanded G (3 * n + 8) (fun _ => 12) := by
  have init := S.double_degrees
  rw [Fintype.card_fin] at init
  have hh := ((left_end h hn).add (right_end h hn)) _ _ init
  rw [show 3 * n - 4 + (6 + 6) = 3 * n + 8 by omega] at hh
  refine hh.weaken fun i => ?_
  dsimp only
  have := span h i
  omega

end West

end SimpleGraph.Contacts
