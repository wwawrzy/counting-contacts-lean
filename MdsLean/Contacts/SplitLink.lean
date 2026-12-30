/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Sphere
import MdsLean.Contacts.Removal
import MdsLean.Contacts.Growth

/-!
# Lemma 2.2, Case 2

After contracting yu into any chosen neighbor u, keep u on one side of the
split and all other neighbors of y on the other. The latter are connected
along the link of y. Grow the two sides from these seeds within the old part.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type} {G : SimpleGraph V} {f : V → C} {y u : V}

/-- Starting next to u we can reach every other neighbor along the open link. -/
def OpenLink (G : SimpleGraph V) (y u : V) : Prop :=
  ∃ r, G.Adj y r ∧ r ≠ u ∧ ∀ p : V → Prop, p r →
    (∀ a b, G.Adj y a → a ≠ u → G.Adj y b → b ≠ u → G.Adj a b → p a → p b) →
      ∀ z, G.Adj y z → z ≠ u → p z

/-- The order starts at u. The first step reaches the first vertex of the
path. Every subsequent step before the return to u follows an edge. -/
theorem Sphere.openLink [Fintype V] (S : Sphere G) (hu : G.Adj y u) : OpenLink G y u := by
  refine ⟨S.next y u, S.first hu, (S.next_distinct hu).2, ?_⟩
  intro p hp step z hz
  refine S.around y (fun v => v ≠ u → p v) hu hz (fun h => (h rfl).elim) ?_
  intro a ha h hne
  by_cases e : a = u
  · rwa [e]
  exact step a _ ha e (S.first ha) hne (S.second ha) (h e)

variable [Fintype V]

/-- On the old vertices we record the two new parts by the labels of y and u.
The new label on u is that of y, since they are identified. -/
theorem grow_split (P : Parts G f) (hy : ∀ z, f z = f y → z = y)
    (hu : G.Adj y u) (hB : ∀ z, G.Adj y z → f z = f u) (L : OpenLink G y u) :
    ∃ g : V → C, Parts G g ∧ g y = f y ∧ g u = f y ∧
      (∀ z, G.Adj y z → z ≠ u → g z = f u) ∧
      (∀ z, f z = f u → g z = f u ∨ g z = f y) ∧
      (∀ z, f z ≠ f u → g z = f z) := by
  obtain ⟨r, hr, hru, path⟩ := L
  have hne : f u ≠ f y := fun e => hu.ne (hy u e).symm
  -- Outside the part of u nothing changes. Within it the seeds are N(y).
  let R := univ.filter fun z => f z ≠ f u ∨ G.Adj y z
  have root (z : V) (hz : G.Adj y z) : z ∈ R := mem_filter.mpr ⟨mem_univ _, .inr hz⟩
  obtain ⟨F⟩ := P.grow (R := R) ⟨u, root u hu⟩ (by
    intro c
    by_cases h : c = f u
    · exact ⟨u, root u hu, h.symm⟩
    obtain ⟨z, rfl⟩ := P.onto c
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, .inl h⟩, rfl⟩)
  -- A vertex inherits the side of the earlier neighbor from which it was reached.
  let g : V → C := fun z => if (F.rep z).val = u then f y else f z
  have old (z) (hz : f z ≠ f u) : g z = f z :=
    if_neg fun e => hz ((F.rep_label z).symm.trans (congrArg f e))
  have gy : g y = f y := old y hne.symm
  have atSeed (z) (hz : G.Adj y z) : (F.rep z).val = z :=
    congrArg Subtype.val (F.rep_root ⟨z, root z hz⟩)
  have gu : g u = f y := if_pos (atSeed u hu)
  have rest (z) (hz : G.Adj y z) (hne : z ≠ u) : g z = f u :=
    (if_neg (fun e => hne ((atSeed z hz).symm.trans e))).trans (hB z hz)
  have side (z) (hz : f z = f u) : g z = f u ∨ g z = f y := by
    unfold g
    split <;> simp [hz]
  refine ⟨g, ?_, gy, gu, rest, side, old⟩
  apply parts_of_propagate
  · intro c
    by_cases hc : c = f u
    · exact ⟨r, (rest r hr hru).trans hc.symm⟩
    obtain ⟨z, rfl⟩ := P.onto c
    exact ⟨z, old z hc⟩
  intro p a b hab ha step
  have both (v w) (hl : g v = g w) (he : G.Adj v w) : p v ↔ p w :=
    ⟨step v w hl he, step w v hl.symm he.symm⟩
  have climb (z) : p z ↔ p (F.rep z).val := by
    refine F.climb (p := p) (fun v w e he => step v w ?_ he) z
    have eq := (F.rep_label v).symm.trans ((congrArg (fun t : R => f t.val) e).trans
      (F.rep_label w))
    simp only [g, e, eq]
  have first (z) (hz : g z = f y) : p z ↔ p u := by
    by_cases e : (F.rep z).val = u
    · rw [climb z, e]
    have h : f z = f y := (show g z = f z from if_neg e).symm.trans hz
    rw [hy z h]
    exact both y u (gy.trans gu.symm) hu
  have second (z) (hz : g z = f u) : p z ↔ p r := by
    have e : (F.rep z).val ≠ u := fun h => hne (hz.symm.trans (if_pos h))
    have ef : f (F.rep z).val = f u := (F.rep_label z).trans
      ((show g z = f z from if_neg e).symm.trans hz)
    have he := (mem_filter.mp (F.rep z).property).2.resolve_left (not_not.mpr ef)
    refine (climb z).trans (path (fun x => p x ↔ p r) Iff.rfl ?_ _ he e)
    intro v w hv ev hw ew edge ih
    exact (both v w ((rest v hv ev).trans (rest w hw ew).symm) edge).symm.trans ih
  by_cases hy' : g a = f y
  · exact (first b (hab.symm.trans hy')).mpr ((first a hy').mp ha)
  by_cases hu' : g a = f u
  · exact (second b (hab.symm.trans hu')).mpr ((second a hu').mp ha)
  have na : f a ≠ f u := fun e => (side a e).elim hu' hy'
  have nb : f b ≠ f u := fun e => (side b e).elim
    (fun h => hu' (hab.trans h)) (fun h => hy' (hab.trans h))
  rw [old a na, old b nb] at hab
  refine (P.propagate (p := fun v => f v ≠ f u ∧ p v) hab ⟨na, ha⟩ ?_).2
  rintro v w hvw he ⟨hv, hp⟩
  have hw : f w ≠ f u := hvw ▸ hv
  exact ⟨hw, step v w (by rw [old v hv, old w hw, hvw]) he hp⟩

/-- Check the transfer of contacts for any specified connected split
with u and the other neighbors of y on opposite sides. -/
theorem split_transfer (hy : ∀ z, f z = f y → z = y)
    (hu : G.Adj y u) (hB : ∀ z, G.Adj y z → f z = f u) (L : OpenLink G y u)
    {g : V → C} (Q : Parts G g) (gy : g y = f y) (gu : g u = f y)
    (rest : ∀ z, G.Adj y z → z ≠ u → g z = f u)
    (side : ∀ z, f z = f u → g z = f u ∨ g z = f y)
    (old : ∀ z, f z ≠ f u → g z = f z) :
    Parts (shrink G (into hu.ne.symm)) (fun x : Others y => g x.val) ∧
      ∀ x : Others y, k G f x.val ≤
        k (shrink G (into hu.ne.symm)) (fun z : Others y => g z.val) x := by
  let π := into hu.ne.symm
  let H := shrink G π
  let h : Others y → C := fun z => g z.val
  have lab (z : V) : h (π z) = g z := by
    by_cases hz : z = y
    · subst z
      simp only [h, π, into_self, gu, gy]
    exact congrArg h (into_rest hu.ne.symm ⟨z, hz⟩)
  have contact (x : Others y) {z : V} (he : G.Adj x.val z) (hne : g z ≠ g x.val) :
      g z ∈ foreign H h x := by
    refine mem_foreign.mpr ⟨hne, π z, ⟨?_, x.val, z, into_rest _ _, rfl, he⟩, lab z⟩
    exact fun e => hne ((lab z).symm.trans (congrArg h e.symm))
  refine ⟨Q.shrink (into_parts hu).onto lab, fun x => ?_⟩
  have ne : f x.val ≠ f y := fun e => x.property (hy x.val e)
  -- Map contacts back to their old labels. For vertices in P, a contact
  -- between the two new parts replaces the contact with the singleton.
  let back := fun c => if c = f y ∨ c = f u then
    (if f x.val = f u then f y else f u) else c
  suffices foreign G f x.val ⊆ (foreign H h x).image back from
    (card_le_card this).trans card_image_le
  intro c hc
  obtain ⟨hne, z, hxz, rfl⟩ := mem_foreign.mp hc
  by_cases hz : z = y
  · subst z
    have hx := hB _ hxz.symm
    by_cases e : x.val = u
    · -- u becomes adjacent to all other neighbors of y.
      obtain ⟨r, hr, hru, _⟩ := L
      have gx : g x.val = f y := e ▸ gu
      have gr := rest r hr hru
      have ey : f u ≠ f y := hx ▸ ne
      refine mem_image.mpr ⟨f u, mem_foreign.mpr ⟨?_, π r, ⟨?_, y, r, ?_, rfl, hr⟩,
        (lab r).trans gr⟩, by simp [back, hx]⟩
      · change f u ≠ g x.val
        rwa [gx]
      · intro hxr
        exact ey (gr.symm.trans ((lab r).symm.trans ((congrArg h hxr.symm).trans gx)))
      · exact (into_self hu.ne.symm).trans (Subtype.ext e.symm)
    · -- Each of the other neighbors of y sees u instead.
      have gx := rest _ hxz.symm e
      refine mem_image.mpr ⟨g y, contact x hxz ?_, by simp [back, gy, hx]⟩
      rw [gy, gx, ← hx]
      exact ne.symm
  have nz : f z ≠ f y := fun e => hz (hy z e)
  by_cases hp : f z = f u
  · -- A vertex outside P still sees at least one of the two parts.
    have nx : f x.val ≠ f u := fun e => hne (hp.trans e.symm)
    have gz := side z hp
    refine mem_image.mpr ⟨g z, contact x hxz ?_, by simp [back, or_comm.mp gz, nx, hp]⟩
    rw [old x.val nx]
    exact gz.elim (fun h => h ▸ nx.symm) (fun h => h ▸ ne.symm)
  -- Contacts with all other parts are unchanged.
  refine mem_image.mpr ⟨g z, contact x hxz ?_, by simp [back, old z hp, nz, hp]⟩
  rw [old z hp]
  by_cases hx : f x.val = f u
  · exact (side _ hx).elim (fun h => h ▸ hp) (fun h => h ▸ nz)
  rwa [old _ hx]

/-- Case 2 of Lemma 2.2. First contract the edge yu. The first new part
contains u, the second contains every other neighbor of y. -/
theorem split_after_contraction (P : Parts G f) (hy : ∀ z, f z = f y → z = y)
    (hu : G.Adj y u) (hB : ∀ z, G.Adj y z → f z = f u) (L : OpenLink G y u) :
    ∃ h : Others y → C, Parts (shrink G (into hu.ne.symm)) h ∧
      ∀ x : Others y, k G f x.val ≤ k (shrink G (into hu.ne.symm)) h x := by
  obtain ⟨g, Q, gy, gu, rest, side, old⟩ := grow_split P hy hu hB L
  exact ⟨_, split_transfer hy hu hB L Q gy gu rest side old⟩

end SimpleGraph.Contacts
