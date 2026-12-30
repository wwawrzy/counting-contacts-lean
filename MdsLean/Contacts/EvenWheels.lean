/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.WheelRims
import MdsLean.Contacts.Bisect
import MdsLean.Contacts.Identify
import MdsLean.Contacts.SewnLinks
import MdsLean.Contacts.RingCode

/-!
# Lemma 3.2 for r = 4

Take a wheel with an even rim and a second vertex adjacent to its entire
rim. To lengthen the rim, subdivide one rim edge and join the new vertex
to both centers. For odd order attach a wheel with rim length four along
a rim edge. In the completed drawing this identifies the two triangles
formed by that edge and the common exterior vertex.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

/-- The two vertices 0 and 5 are joined to the whole rim 1, 2, 3, 4. -/
def ring6 : Fin 6 → List (Fin 6) :=
  (#v[[1,2,3,4], [0,4,5,2], [0,1,5,3], [0,2,5,4], [0,3,5,1], [1,4,3,2]] : Vector _ 6).get

theorem ring6_valid : RingCode.Valid ring6 := by decide +kernel

theorem ring6_degree (i : Fin 6) : (nbr ring6_valid.graph i).card = 4 := by
  rw [ring6_valid.degree]
  exact (by decide : ∀ i, (ring6 i).length = 4) i

/-- Subdivision of the distinguished rim edge increases the degrees of
the two centers by one and leaves all rim degrees equal to four. -/
theorem subdivide_rim {n : ℕ} (hn : 4 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V) (B : Bisect G x y),
      Fintype.card V = n + 2 ∧ ¬ G.Adj B.a B.b ∧
      ∀ i, (nbr G i).card = if i = B.a ∨ i = B.b then n else 4 := by
  induction n, hn using Nat.le_induction with
  | base =>
    let B : Bisect ring6_valid.graph 1 2 :=
      ⟨ring6_valid.sphere, (by decide : (2 : Fin 6) ∈ ring6 1), by
        change RingCode.next ring6 1 2 ≠ RingCode.next ring6 2 1
        decide⟩
    refine ⟨Fin 6, inferInstance, _, 1, 2, B, Fintype.card_fin _, ?_, fun i => by simp [ring6_degree]⟩
    change RingCode.next ring6 2 1 ∉ ring6 (RingCode.next ring6 1 2)
    decide
  | succ n _ ih =>
    obtain ⟨V, _, G, x, y, B, order, apart, degree⟩ := ih
    refine ⟨Option V, inferInstance, B.graph, some x, none, B.again, ?_, ?_, ?_⟩
    · rw [Fintype.card_option, order]
    · rw [show B.again.a = some B.a from B.first_left,
        show B.again.b = some B.b from B.first_right, B.old]
      exact fun he => apart he.1
    have a : B.again.a = some B.a := B.first_left
    have b : B.again.b = some B.b := B.first_right
    rintro (_ | i)
    · simp [B.new_degree, a, b]
    rw [B.old_degree, degree, a, b]
    simp only [Option.some.injEq]
    split <;> omega

/-- A wheel with a vertex outside adjacent to its entire rim.
The two centers see all other vertices and the rim is an induced cycle. -/
structure DoubleWheel {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    (B : Bisect G x y) (n : ℕ) : Prop where
  size : Fintype.card V = n + 2
  apart : ¬ G.Adj B.a B.b
  spokes : ∀ i, i ≠ B.a → i ≠ B.b → G.Adj B.a i ∧ G.Adj B.b i
  rim : Puncture.Clean B.S B.a
  centers : (nbr G B.a).card = n ∧ (nbr G B.b).card = n
  four : ∀ i, i ≠ B.a → i ≠ B.b → (nbr G i).card = 4

theorem double_wheel {n : ℕ} (hn : 4 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V) (B : Bisect G x y),
      DoubleWheel B n := by
  obtain ⟨V, _, G, x, y, B, size, apart, degree⟩ := subdivide_rim hn
  have a : (nbr G B.a).card = n := by rw [degree, if_pos (.inl rfl)]
  have b : (nbr G B.b).card = n := by rw [degree, if_pos (.inr rfl)]
  have spoke := full_spokes size B.ab apart a
  have outer (i) (ha : i ≠ B.a) (hb : i ≠ B.b) :=
    full_spokes size B.ab.symm (fun e => apart e.symm) b i hb ha
  have four (i) (ha : i ≠ B.a) (hb : i ≠ B.b) : (nbr G i).card = 4 := by
    rw [degree, if_neg (not_or.mpr ⟨ha, hb⟩)]
  exact ⟨V, inferInstance, G, x, y, B, size, apart, fun i ha hb =>
    ⟨spoke i ha hb, outer i ha hb⟩, double_rim B.S (by omega) B.ab apart outer four, ⟨a, b⟩, four⟩

/-- The selected triangle of the second wheel is 1, 0, 4.
The two centers are 0 and 5, so 1 and 4 are consecutive on its rim. -/
def second_wheel : Tile ring6_valid.graph :=
  ⟨ring6_valid.sphere, 1, 0, (by decide : (0 : Fin 6) ∈ ring6 1)⟩

theorem second_third : second_wheel.z = 4 := by
  change RingCode.next ring6 1 0 = 4
  decide

/-- The second factor really is a wheel on rim 1,2,3,4 with inner
vertex 5 and exterior vertex 0. -/
theorem ring6_wheel :
    Puncture.Clean ring6_valid.sphere 0 ∧
    ∀ i, i ≠ (0 : Fin 6) → i ≠ 5 →
      ring6_valid.graph.Adj 0 i ∧ ring6_valid.graph.Adj 5 i := by
  have spokes : ∀ i : Fin 6, i ≠ 0 → i ≠ 5 → i ∈ ring6 0 ∧ i ∈ ring6 5 := by decide
  refine ⟨double_rim ring6_valid.sphere (by decide) (by decide : (0 : Fin 6) ≠ 5)
    (by decide : (5 : Fin 6) ∉ ring6 0) ?_ (fun i _ _ => ring6_degree i), spokes⟩
  exact fun i hi h => (spokes i hi h).2

/-- Construction before adding the exterior vertex. The two wheels
meet just at x and y. Their union has no extra edges. Then we join
the exterior vertex to the union of their rims. -/
structure GluedWheels {V M : Type} [Fintype V] [Fintype M] {G : SimpleGraph V}
    {x y : V} (B : Bisect G x y) (f : V → M) (g : Fin 6 → M)
    (U : SimpleGraph M) (n : ℕ) : Prop where
  shortRim : Puncture.Clean ring6_valid.sphere 0
  shared : ∀ i u, i ≠ B.a → u ≠ 0 →
    (f i = g u ↔ (i = x ∧ u = 1) ∨ (i = y ∧ u = 4))
  before : ∀ i j, i ≠ f B.a → j ≠ f B.a →
    (U.Adj i j ↔
      (∃ v w, v ≠ B.a ∧ w ≠ B.a ∧ f v = i ∧ f w = j ∧ G.Adj v w) ∨
      (∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ g v = i ∧ g w = j ∧ ring6_valid.graph.Adj v w))
  exterior : nbr U (f B.a) = (nbr G B.a).image f ∪ (nbr ring6_valid.graph 0).image g
  overlap : (nbr G B.a).image f ∩ (nbr ring6_valid.graph 0).image g = {f x, f y}
  count : ((nbr G B.a).image f ∪ (nbr ring6_valid.graph 0).image g).card = n + 2

theorem glue_before_exterior {V M : Type} [Fintype V] [Fintype M] {G : SimpleGraph V}
    {x y : V} {B : Bisect G x y} {n : ℕ} (W : DoubleWheel B n) {U : SimpleGraph M}
    {f : V → M} {g : Fin 6 → M} (J : Sewn B.tile.disk second_wheel.disk f g U)
    (hx : f x = g 1) (hy : f y = g 4) (ha : f B.a = g 0) :
    GluedWheels B f g U n := by
  obtain ⟨cycle, spoke⟩ := ring6_wheel
  have shared (i : V) (u : Fin 6) (hi : i ≠ B.a) (_ : u ≠ 0) :
      f i = g u ↔ (i = x ∧ u = 1) ∨ (i = y ∧ u = 4) := by
    constructor
    · intro h
      have atSeam : i ∈ B.tile.disk.rim ↔ i = x ∨ i = y ∨ i = B.a := B.tile.mem
      rcases atSeam.mp (J.seam.on_left h) with e | e | e
      · exact .inl ⟨e, J.seam.right (h.symm.trans ((congrArg f e).trans hx))⟩
      · exact .inr ⟨e, J.seam.right (h.symm.trans ((congrArg f e).trans hy))⟩
      exact (hi e).elim
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hx
    exact hy
  have meet : (nbr G B.a).image f ∩ (nbr ring6_valid.graph 0).image g = {f x, f y} := by
    ext z
    constructor
    · intro h
      obtain ⟨l, r⟩ := mem_inter.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp l
      obtain ⟨u, hu, eq⟩ := mem_image.mp r
      rcases (shared i u (mem_nbr.mp hi).ne.symm (mem_nbr.mp hu).ne.symm).mp eq.symm with h | h
      · exact mem_insert.mpr (.inl (congrArg f h.1))
      exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg f h.1)))
    rw [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_nbr.mpr B.xa.symm), ?_⟩
      exact mem_image.mpr ⟨1, mem_nbr.mpr (spoke 1 (by decide) (by decide)).1, hx.symm⟩
    refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_nbr.mpr B.ya.symm), ?_⟩
    exact mem_image.mpr ⟨4, mem_nbr.mpr (spoke 4 (by decide) (by decide)).1, hy.symm⟩
  refine ⟨cycle, shared, ?_, J.on ha, meet, ?_⟩
  · intro i j hi hj
    rw [J.adj]
    constructor
    · rintro (⟨v, w, hv, hw, h⟩ | ⟨v, w, hv, hw, h⟩)
      · exact .inl ⟨v, w, fun e => hi (hv.symm.trans (congrArg f e)),
          fun e => hj (hw.symm.trans (congrArg f e)), hv, hw, h⟩
      exact .inr ⟨v, w, fun e => hi (hv.symm.trans ((congrArg g e).trans ha.symm)),
        fun e => hj (hw.symm.trans ((congrArg g e).trans ha.symm)), hv, hw, h⟩
    rintro (⟨v, w, _, _, h⟩ | ⟨v, w, _, _, h⟩)
    · exact .inl ⟨v, w, h⟩
    exact .inr ⟨v, w, h⟩
  have h := card_union_add_card_inter ((nbr G B.a).image f) ((nbr ring6_valid.graph 0).image g)
  rw [meet, card_pair (J.seam.left.ne B.edge.ne), card_image_of_injective _ J.seam.left,
    card_image_of_injective _ J.seam.right, W.centers.1, ring6_degree] at h
  omega

/-- Identify the rim edge xy with 1–4 and the exterior vertex with 0.
The two rim endpoints have degree six. Only the exterior vertex gains
two additional neighbors outside the old wheel. -/
theorem two_wheels {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {B : Bisect G x y} {n : ℕ} (W : DoubleWheel B n) :
    ∃ (M : Type) (_ : Fintype M) (U : SimpleGraph M) (f : V → M) (g : Fin 6 → M),
      Sewn B.tile.disk second_wheel.disk f g U ∧
      f x = g 1 ∧ f y = g 4 ∧ f B.a = g 0 ∧ GluedWheels B f g U n ∧ Fintype.card M = n + 5 ∧
      (∀ i, (nbr U (f i)).card = if i = B.a then n + 2 else if i = B.b then n
        else if i = x ∨ i = y then 6 else 4) ∧
      ∀ u, u ∉ second_wheel.disk.rim → (nbr U (g u)).card = 4 := by
  let L := B.tile
  let R := second_wheel
  let M := MatchRims.Joined V R.disk
  let f : V → M := Sum.inl
  let g : Fin 6 → M := MatchRims.enter R.disk (L.identify R)
  have J := (L.match_faces R).seam.paste
  have join (u : Fin 6) (hu : u ∈ R.corners) : f (L.identify R u) = g u :=
    MatchRims.coincide.mpr ⟨hu, rfl⟩
  have x1 := join _ R.cx
  have y4 := join _ R.cz
  have a0 := join _ R.cy
  rw [L.identify_x] at x1
  rw [L.identify_z, show R.z = 4 from second_third] at y4
  rw [L.identify_y] at a0
  have pair := glue_before_exterior W J x1 y4 a0
  refine ⟨M, inferInstance, _, f, g, J, x1, y4, a0, pair, ?_, ?_, ?_⟩
  · have size := J.seam.size
    rw [show L.disk.rim = L.corners from rfl, L.card, Fintype.card_fin] at size
    have := W.size
    change Fintype.card M + _ = _ at size
    omega
  · intro i
    have atSeam : i ∈ L.disk.rim ↔ i = x ∨ i = y ∨ i = B.a := L.mem
    have ha := B.xa.ne
    have hb := B.xb.ne
    have hc := B.ya.ne
    have hd := B.yb.ne
    by_cases ext : i = B.a
    · rw [ext, if_pos rfl, pair.exterior, pair.count]
    by_cases seam : i ∈ L.disk.rim
    · obtain ⟨u, eq⟩ := (J.seam.domain i).mp seam
      have gain := congrArg (fun k : ℕ => k - 2) (J.on_degree eq)
      simp only [Nat.add_sub_cancel, ring6_degree] at gain
      refine gain.trans ?_
      rcases atSeam.mp seam with e | e | e
      · rw [e, if_neg ha, if_neg hb, if_pos (.inl rfl), W.four _ ha hb]
      · rw [e, if_neg hc, if_neg hd, if_pos (.inr rfl), W.four _ hc hd]
      · exact (ext e).elim
    rw [J.off_degree seam]
    have miss := mt atSeam.mpr seam
    rw [if_neg (by tauto)]
    split
    next e => rw [e]; exact W.centers.2
    next h =>
      rw [if_neg (by tauto)]
      exact W.four i (by tauto) h
  · intro u hu
    rw [J.swap.off_degree hu, ring6_degree]

/-- The even construction starts at order six and the odd one at nine. -/
theorem even_wheels {q : ℕ} (hq : 6 ≤ q) (odd : q % 2 ≠ 0 → 9 ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : Tile G),
      Fintype.card V = q ∧ ∀ i, (nbr G i).card % 2 = 0 := by
  by_cases even : q % 2 = 0
  · obtain ⟨V, _, G, x, y, B, W⟩ := double_wheel (n := q - 2) (by omega)
    have := W.size
    refine ⟨V, inferInstance, G, B.tile, by omega, fun i => ?_⟩
    by_cases ha : i = B.a
    · rw [ha, W.centers.1]; omega
    by_cases hb : i = B.b
    · rw [hb, W.centers.2]; omega
    rw [W.four i ha hb]
  have h9 := odd even
  obtain ⟨V, _, G, x, y, B, W⟩ := double_wheel (n := q - 5) (by omega)
  obtain ⟨M, _, U, f, g, J, _, _, _, _, size, degree, off⟩ := two_wheels W
  have from_left (i : V) : (nbr U (f i)).card % 2 = 0 := by
    rw [degree]
    split_ifs <;> omega
  refine ⟨M, inferInstance, U, ⟨J.sphere, f x, f y, J.edge B.edge⟩, by omega, ?_⟩
  intro z
  rcases J.seam.cover z with ⟨i, rfl⟩ | ⟨u, rfl⟩
  · exact from_left i
  by_cases hu : u ∈ second_wheel.disk.rim
  · obtain ⟨i, hi⟩ := (J.seam.range u).mp hu
    rw [hi]
    exact from_left i
  rw [off u hu]

end SimpleGraph.Contacts
