/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.CutVertex

/-!
# A spanning triangulation is equivalent to excluding K₅ and K₃,₃ minors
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

theorem at_most_four (G : SimpleGraph V) (hn : Fintype.card V ≤ 4) : Plane G := by
  let L : Tile (⊤ : SimpleGraph (Fin 3)) := ⟨triangle,0,1,by decide⟩
  have hc : L.corners = univ := eq_univ_of_card L.corners (by rw [L.card,Fintype.card_fin])
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Option (Fin 3)) by simpa using hn)
  have ht : ∀ i j : Option (Fin 3), i ≠ j →
      (fan (⊤ : SimpleGraph (Fin 3)) L.corners).Adj i j := by
    rintro (_|i) (_|j) he
    · exact (he rfl).elim
    · exact fan_left.mpr (by rw [hc]; exact mem_univ j)
    · exact fan_right.mpr (by rw [hc]; exact mem_univ i)
    · exact fun h => he (congrArg some h)
  exact L.insertSphere.plane.embed f.injective (fun _ _ he => ht _ _ (f.injective.ne he.ne))

omit [Fintype V] in
theorem Divide.order {A B D : Finset V} (P : Divide G A B D) (h : Robust G k) :
    k ≤ D.card := by
  by_contra! hh
  obtain ⟨i,hi,hin⟩ := P.left
  obtain ⟨j,hj,hjn⟩ := P.right
  have h1 : i ∉ D := fun he => hin ((P.both _).mpr he).2
  have h2 : j ∉ D := fun he => hjn ((P.both _).mpr he).1
  apply hjn (h D hh (· ∈ A) i j h1 h2 hi _)
  intro x y hx _ he ha
  exact ((P.edges _ _ he).resolve_right (fun g => hx ((P.both x).mp ⟨ha,g.1⟩))).2

theorem step (hp : G.IsPlanar) (ih : Smaller.{l} (Fintype.card V)) : Plane G := by
  by_cases hn : 5 ≤ Fintype.card V
  · by_cases h3 : Robust G 3
    · exact by_contraction hn hp ih h3
    by_cases h2 : Robust G 2
    · obtain ⟨A,B,D,hd,P⟩ := divide_of_failure h3
      have hh := P.order h2
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp (show D.card = 2 by omega)
      exact P.join (P.frame h2 hne hp ih) (P.swap.frame h2 hne hp ih)
    · obtain ⟨A,B,D,hd,P⟩ := divide_of_failure h2
      have hh := P.sizes
      by_cases h : 3 ≤ A.card
      · exact P.at_most_one (by omega) h hp ih
      · exact P.swap.at_most_one (by omega) (by omega) hp ih
  · exact at_most_four G (by omega)

theorem all_orders (n : ℕ) : Smaller.{l} n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ H hn hp
    exact step hp (ih _ hn)

end Wagner

/-- For every finite graph, a combinatorial spherical completion exists
at orders at least three exactly when both forbidden minors are absent. -/
theorem plane_iff_isPlanar {V : Type*} [Fintype V] {G : SimpleGraph V} :
    Plane G ↔ G.IsPlanar :=
  ⟨Plane.isPlanar, Wagner.all_orders (Fintype.card V+1) V G (Nat.lt_succ_self _)⟩

end SimpleGraph.Contacts
