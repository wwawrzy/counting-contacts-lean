/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Bridge

/-!
# Separation at a nonfacial triangle

Root a spanning tree at z, with both x and y as children. A cut in its dual
tree separates the two faces at xy. The boundary cannot leave the triangle
xyz, since any outside vertex of greatest height would have to have two
parents. In particular the opposite corners at xy cannot already be joined.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {x y z : V}

namespace Sphere

variable (S : Sphere T)

include S in
theorem star_tree (z : V) :
    ∃ F : Forest T (fun _ => ()) {z}, ∀ w, T.Adj z w → F.up w = z := by
  haveI : Nonempty V := ⟨z⟩
  have P := trivial_parts S.connected
  obtain ⟨F⟩ := P.forest (R := {z}) (fun _ => ⟨z, mem_singleton_self _, rfl⟩)
  let par := fun v => if T.Adj z v then z else F.up v
  let d := fun v => if v = z then 0 else F.ht v + 1
  refine ⟨⟨par, d, fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro v hv
    have e := mem_singleton.mp hv
    unfold par
    rw [F.root v hv]
    split <;> simp [e]
  · intro v hv
    have hn : v ≠ z := fun e => hv (mem_singleton.mpr e)
    by_cases h : T.Adj z v
    · simp [par, h, h.symm, d, hn]
    · have hF := F.step v hv
      simp only [par, if_neg h, d, if_neg hn]
      refine ⟨hF.1, ?_⟩
      split <;> omega
  · intro w hw
    exact if_pos hw

/-- At a locally mixed link there is a directed change from true to false.
The pass condition is needed at this vertex only. -/
theorem local_change {R : Finset V} (F : Forest T (fun _ => ()) R) (p : V → V → Prop)
    (turn : ∀ i j, T.Adj i j → (p i j ↔ p j (S.next i j)))
    (pass : ∀ j, T.Adj x j → j ∉ F.near x → (p x j ↔ p j x))
    (hx : Mixed T p x) : ∃ w, w ∈ F.near x ∧ Mixed T p w ∧ ¬ p x w := by
  obtain ⟨y, u, hy, hu, hp, hn⟩ := hx
  obtain ⟨i, hi, hpi, hni⟩ := S.exit_link x (p x) hy hu hp hn
  let w := S.next x i
  have hw : T.Adj x w := S.first hi
  have hpx : p w x := by
    have e := (turn _ _ (S.second hi)).mp ((turn _ _ hi).mp hpi)
    rwa [S.face hi] at e
  have ne : ¬ (p w x ↔ p x w) := fun h => hni (h.mp hpx)
  exact ⟨w, by by_contra h; exact ne (pass _ hw h).symm,
    S.mixed_at p (fun h => turn _ _ h) hw.symm ne, hni⟩

/-- No mixed link off the three specified vertices. -/
theorem boundary_contained (F : Forest T (fun _ => ()) {z}) (fx : F.up x = z)
    (fy : F.up y = z) (p : V → V → Prop)
    (turn : ∀ i j, T.Adj i j → (p i j ↔ p j (S.next i j)))
    (pass : ∀ i j, i ≠ x → i ≠ y → T.Adj i j → j ∉ F.near i → (p i j ↔ p j i))
    {u} (hx : u ≠ x) (hy : u ≠ y) (hz : u ≠ z) : ¬ Mixed T p u := by
  intro hu
  let A := univ.filter fun v => v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ Mixed T p v
  obtain ⟨a, ha, hmax⟩ := exists_max_image A F.ht
    ⟨u, mem_filter.mpr ⟨mem_univ _, hx, hy, hz, hu⟩⟩
  obtain ⟨_, ax, ay, az, am⟩ := mem_filter.mp ha
  have unique (w) (h : w ∈ F.near a) (hw : Mixed T p w) : F.up a = w := by
    rcases (F.mem_near a w).mp h with ⟨hn, he⟩ | ⟨_, he⟩
    · have wx : w ≠ x := fun e => az (he.symm.trans ((congrArg F.up e).trans fx))
      have wy : w ≠ y := fun e => az (he.symm.trans ((congrArg F.up e).trans fy))
      have wz : w ≠ z := fun e => hn (mem_singleton.mpr e)
      have hh := (F.step w hn).2
      rw [he] at hh
      exact (hh.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _, wx, wy, wz, hw⟩))).elim
    · exact he
  obtain ⟨b, hb, hmb, hnb⟩ := S.local_change F p turn (fun j => pass a j ax ay) am
  let q := fun i j => ¬ p i j
  have mq : Mixed T q a := by
    obtain ⟨i, j, hi, hj, hp, hn⟩ := am
    exact ⟨j, i, hj, hi, hn, not_not.mpr hp⟩
  obtain ⟨c, hc, hmc, hnc⟩ := S.local_change F q
    (fun i j h => not_congr (turn i j h)) (fun j h h' => not_congr (pass a j ax ay h h')) mq
  have hmc' : Mixed T p c := by
    obtain ⟨i, j, hi, hj, hp, hn⟩ := hmc
    exact ⟨j, i, hj, hi, not_not.mp hn, hp⟩
  exact hnc (((unique b hb hmb).symm.trans (unique c hc hmc')) ▸ hnb)

end Sphere

namespace Sphere

variable (S : Sphere T)

/-- A third common neighbour makes the diagonal flip legal. -/
theorem flippable (hn : 4 ≤ Fintype.card V) (he : T.Adj x y)
    (hx : T.Adj z x) (hy : T.Adj z y)
    (ha : z ≠ S.next x y) (hb : z ≠ S.next y x) :
    ¬ T.Adj (S.next x y) (S.next y x) := by
  intro hc
  obtain ⟨F, hs⟩ := S.star_tree z
  have hf : y ∉ F.near x := by
    rw [F.mem_near, hs x hx, hs y hy]
    exact fun h => h.elim (fun h => hx.ne h.2) (fun h => hy.ne h.2)
  obtain ⟨p, turn, ne, pass⟩ := S.cut_cotree hn F (card_singleton _) he hf
  have mono {v} (h1 : v ≠ x) (h2 : v ≠ y) (h3 : v ≠ z)
      {u w} (hu : T.Adj v u) (hw : T.Adj v w) : p v u ↔ p v w := by
    have hm := S.boundary_contained F (hs x hx) (hs y hy) p turn pass h1 h2 h3
    exact ⟨fun h => by by_contra hn'; exact hm ⟨u, w, hu, hw, h, hn'⟩,
      fun h => by by_contra hn'; exact hm ⟨w, u, hw, hu, h, hn'⟩⟩
  have outer {i j} (h : T.Adj i j) : p i j ↔ p (S.next i j) i := by
    have hh := (turn _ _ h).trans (turn _ _ (S.second h))
    rwa [S.face h] at hh
  have a := S.next_distinct he
  have b := S.next_distinct he.symm
  apply ne
  exact (outer he).trans ((mono a.1 a.2 ha.symm (S.first he).symm hc).trans
    ((turn _ _ hc).trans ((mono b.2 b.1 hb.symm (S.second hc) (S.first he.symm).symm).trans
      (outer he.symm).symm)))

end Sphere

end SimpleGraph.Contacts
