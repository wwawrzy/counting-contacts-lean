/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.FillFaces

/-!
# Additional vertices along selected edges

An insertion in a face incident with an old edge increases both endpoint
degrees by one. The same edge may be used again. Extra increases at a
third corner are harmless.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable {W : Type} {G : SimpleGraph W} {m n q : ℕ} {d e : W → ℕ} {x y : W}

/-- A sequence costing m new vertices and giving increments at least d.
It can be applied after any previous expansion retaining the old edges. -/
def Boost (G : SimpleGraph W) (m : ℕ) (d : W → ℕ) :=
  ∀ (q) (a : W → ℕ), Expanded G q a → Expanded G (q + m) (fun i => a i + d i)

namespace Boost

theorem zero (G : SimpleGraph W) : Boost G 0 (fun _ => 0) := by
  intro q a ha
  exact ha

theorem edge (h : G.Adj x y) : Boost G 1 (fun i => if i = x ∨ i = y then 1 else 0) := by
  rintro q a ⟨Z, _, U, S, f, hf, hg, rfl, hd⟩
  let A : Tile U := ⟨S,_,_,hg _ _ h⟩
  refine ⟨Option Z,inferInstance,_,A.insertSphere,some ∘ f,(Option.some_injective Z).comp hf,
    fun i j he => fan_some.mpr (hg i j he),Fintype.card_option,?_⟩
  intro i
  rw [Function.comp_apply,fan_old_card]
  refine Nat.add_le_add (hd i) ?_
  dsimp only
  split
  · next hi =>
      have hm : f i ∈ A.corners := by
        rcases hi with rfl|rfl
        · exact A.cx
        · exact A.cy
      rw [if_pos hm]
  · exact Nat.zero_le _

theorem add (h : Boost G m d) (k : Boost G n e) :
    Boost G (m + n) (fun i => d i + e i) := by
  intro q a ha
  simpa only [Nat.add_assoc] using k _ _ (h _ _ ha)

theorem lower (h : Boost G m d) (he : ∀ i, e i ≤ d i) : Boost G m e := by
  intro q a ha
  exact (h _ _ ha).weaken fun i => Nat.add_le_add_left (he i) _

theorem repeat_edge (h : G.Adj x y) (m : ℕ) :
    Boost G m (fun i => if i = x ∨ i = y then m else 0) := by
  induction m with
  | zero => simpa only [ite_self] using zero G
  | succ m ih =>
    exact (ih.add (edge h)).lower fun i => by split <;> omega

end Boost

end SimpleGraph.Contacts
