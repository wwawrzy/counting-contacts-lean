/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.PairJoin
import MdsLean.Contacts.SmallSep

/-!
# Combining the two sides at a separator of order two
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

variable {A B D : Finset V}

/-- The two injections agree exactly where the original vertex sets
overlap. The covering map then embeds the whole graph. -/
theorem Divide.combine (P : Divide G A B D)
    {f : A → W} {g : B → W} (h : Plane U)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (ef : ∀ i j : A, G.Adj i.val j.val → U.Adj (f i) (f j))
    (eg : ∀ i j : B, G.Adj i.val j.val → U.Adj (g i) (g j))
    (eq : ∀ (i : A) (j : B), f i = g j ↔ i.val = j.val) : Plane G := by
  let e (i : V) := if hi : i ∈ A then f ⟨i,hi⟩ else g ⟨i,(P.cover i).resolve_left hi⟩
  have ea (i : V) (hi : i ∈ A) : e i = f ⟨i,hi⟩ := dif_pos hi
  have eb (i : V) (hi : i ∈ B) : e i = g ⟨i,hi⟩ := by
    by_cases ha : i ∈ A
    · rw [ea i ha]; exact (eq _ _).mpr rfl
    · exact dif_neg ha
  apply h.embed (f := e)
  · intro i j he
    rcases P.cover i with hi|hi <;> rcases P.cover j with hj|hj
    · rw [ea i hi,ea j hj] at he; exact congrArg Subtype.val (hf he)
    · rw [ea i hi,eb j hj] at he; exact (eq _ _).mp he
    · rw [eb i hi,ea j hj] at he; exact ((eq _ _).mp he.symm).symm
    · rw [eb i hi,eb j hj] at he; exact congrArg Subtype.val (hg he)
  · intro i j he
    rcases P.edges i j he with ⟨hi,hj⟩|⟨hi,hj⟩
    · rw [ea i hi,ea j hj]; exact ef _ _ he
    · rw [eb i hi,eb j hj]; exact eg _ _ he

/-- Each completion supplies the common edge, whether or not that
edge belonged to the original graph. -/
theorem Divide.join (P : Divide G A B {x,y}) (ha : Framed G A x y) (hb : Framed G B x y) :
    Plane G := by
  obtain ⟨T,S,a,b,ht,ax,by',ab⟩ := ha
  obtain ⟨U,D,c,d,hu,cx,dy,cd⟩ := hb
  let L : Tile T := ⟨S,a,b,ab⟩
  let R : Tile U := ⟨D,c,D.next d c,D.second cd.symm⟩
  have rz : R.z = d := D.face cd.symm
  obtain ⟨I,_,J,f,g,hj,hf,hg,ef,eg,eq⟩ := join_tiles L R
  apply P.combine (f := f) (g := g) hj hf hg (fun i j he => ef i j (ht he))
    (fun i j he => eg i j (hu he))
  intro i j
  rw [eq,rz]
  change i = a ∧ j = c ∨ i = b ∧ j = d ↔ _
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ax.trans cx.symm
    · exact by'.trans dy.symm
  · intro h
    have hh := (P.both i.val).mp ⟨i.property,h.symm ▸ j.property⟩
    rw [mem_insert,mem_singleton] at hh
    rcases hh with hi|hi
    · exact .inl ⟨Subtype.ext (hi.trans ax.symm),Subtype.ext (h.symm.trans (hi.trans cx.symm))⟩
    · exact .inr ⟨Subtype.ext (hi.trans by'.symm),Subtype.ext (h.symm.trans (hi.trans dy.symm))⟩

end Wagner

end SimpleGraph.Contacts
