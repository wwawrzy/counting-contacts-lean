/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SamePart
import MdsLean.Contacts.SewnLinks
import MdsLean.Contacts.Embedding

/-!
# Joining two triangulations along a prescribed edge
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

universe l

variable {V W : Type l} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

/-- Insert a fresh third corner on the left. When the two faces are
identified, only the prescribed two pairs of old vertices coincide. -/
theorem join_tiles (L : Tile T) (R : Tile U) :
    ∃ (I : Type l) (_ : Fintype I) (J : SimpleGraph I) (f : V → I) (g : W → I),
      Plane J ∧ Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, T.Adj i j → J.Adj (f i) (f j)) ∧
      (∀ i j, U.Adj i j → J.Adj (g i) (g j)) ∧
      ∀ i j, f i = g j ↔ i = L.x ∧ j = R.x ∨ i = L.y ∧ j = R.z := by
  let e := L.child.identify R
  let g := MatchRims.enter R.disk e
  let f := fun i : V => (Sum.inl (some i) : MatchRims.Joined (Option V) R.disk)
  have D := (L.child.match_faces R).seam.paste
  refine ⟨_,inferInstance,_,f,g,D.sphere.plane,D.seam.left.comp (Option.some_injective V),
    D.seam.right,fun _ _ h => D.edge (show (fan T L.corners).Adj (some _) (some _) from h),
    fun _ _ h => D.swap.edge h,?_⟩
  intro i j
  change Sum.inl (some i) = MatchRims.enter R.disk e j ↔ _
  rw [MatchRims.coincide]
  change j ∈ R.corners ∧ some i = L.child.identify R j ↔ _
  constructor
  · rintro ⟨hj,h⟩
    rcases R.mem.mp hj with rfl|rfl|rfl
    · rw [L.child.identify_x R] at h
      exact .inl ⟨Option.some.inj h,rfl⟩
    · rw [L.child.identify_y R,show L.child.z = none from L.insert_third] at h
      contradiction
    · rw [L.child.identify_z R] at h
      exact .inr ⟨Option.some.inj h,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨R.cx,(L.child.identify_x R).symm⟩
    · exact ⟨R.cz,(L.child.identify_z R).symm⟩

/-- An induced subgraph has a completion containing the indicated edge. -/
def Framed (G : SimpleGraph V) (A : Finset V) (x y : V) :=
  ∃ (T : SimpleGraph A) (_ : Sphere T) (a b : A),
    G.induce (A : Set V) ≤ T ∧ a.val = x ∧ b.val = y ∧ T.Adj a b

end Wagner

end SimpleGraph.Contacts
