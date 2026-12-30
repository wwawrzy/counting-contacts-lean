/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.ArcSets
import MdsLean.Contacts.Opening

/-!
# Three common marks force a K₅ minor and alternating marks force a K₃,₃ minor
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Wagner

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H T : SimpleGraph V} {U : SimpleGraph W} {S : Sphere T}
  {o x y z u v w i j : V} {n a b c d k t : ℕ}

variable {p : ℕ → V} {e : V → W} {v₁ v₂ : W}

/-- Consecutive neighbours in the chosen embedding are connected by
edges of the graph itself. -/
def OriginalRim (G : SimpleGraph V) (S : Sphere T) (o : V) :=
  ∀ i, T.Adj o i → G.Adj i (S.next o i)

namespace Opening

variable (A : Opening G o U e v₂) (R : Tour S o n p) (L : OriginalRim G S o)
include A R L in
theorem circuit : Circuit U n (e ∘ p) where
  inj hi hj he := R.inj hi hj (A.inj he)
  step i := by
    have hh := L _ (R.adj i)
    rw [R.next] at hh
    exact (A.away _ _ (R.adj i).ne.symm (R.adj (i+1)).ne.symm).mp hh
  close := congrArg e (by simpa using R.wrap 0)

include A R L in
theorem clear (H : U.IsPlanar) (h0 : A.right (p 0)) : Clear p n A.left A.right := by
  let q := e ∘ p
  have C : Circuit U n q := A.circuit R L
  have hu (i) : e o ≠ q i := A.inj.ne (R.adj i).ne
  have hv (i) : v₂ ≠ q i := (A.ne _).symm
  constructor
  · intro i j k hi hj hk hn h1 h2 h3
    exact no_bipartite H (single _ (e o)) (C.bag hi) (C.bag hk)
      (single _ v₂) (C.bag hj) (C.bag hn)
      (Set.disjoint_singleton_left.mpr (avoids hu _ _))
      (Set.disjoint_singleton_left.mpr (avoids hu _ _))
      (C.separate hj.le hn.le)
      (Set.disjoint_singleton_left.mpr (avoids hv _ _))
      (Set.disjoint_singleton_left.mpr (avoids hv _ _))
      (C.separate hk.le le_rfl)
      (pair A.edge) (enter hu hj h1.2) (enter hu hn h3.2)
      (enter hv hi h0.2).swap (C.between hi hj (by omega)) (C.closing hi (by omega) hn).swap
      (enter hv hk h2.2).swap (C.between hj hk hn.le).swap (C.between hk hn le_rfl)
  · intro i j hi hj hn h h1 h1' h2 h2'
    exact no_five H (single _ (e o)) (single _ v₂) (C.bag hi) (C.bag hj) (C.bag hn)
      (pair A.edge) (enter hu hi h.2) (enter hu hj h1.2) (enter hu hn h2.2)
      (enter hv hi h0.2) (enter hv hj h1'.2) (enter hv hn h2'.2)
      (C.between hi hj hn.le) (C.closing hi hj.le hn).swap (C.between hj hn le_rfl)

include A L in
theorem reverse_contraction (H : U.IsPlanar) (h : G ≤ T)
    (hu : 3 ≤ (nbr U (e o)).card) (hv : 3 ≤ (nbr U v₂).card) : Plane U := by
  obtain ⟨p,k,R,Q⟩ := find_gap S (A.left_two hu) (A.right_two hv)
    (fun _ hx => h (A.left_adj hx)) (fun _ hy => h (A.right_adj hy))
    (fun _ R => A.clear R L H)
  exact A.split_plane h R Q

end Opening

end Wagner

end SimpleGraph.Contacts
