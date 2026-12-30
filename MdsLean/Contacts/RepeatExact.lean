/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.SamePart

/-!
# Attaining the first bound of Theorem 1.2

In the chosen face keep the base xy. At each step join a new vertex to
x, y and the previous third corner z, and give it the label of z. The
vertices added in this way form a path starting at the original z.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace Tile

variable {V C : Type} [Fintype V] {T : SimpleGraph V} (B : Tile T) {f : V → C}

/-- At either end of the base the label of z was already present.
At z itself the new vertex is in the same part. -/
theorem old_contacts (f : V → C) (i : V) :
    foreign (fan T B.corners) (repeatAt f B.z) (some i) = foreign T f i := by
  ext c
  rw [mem_foreign, mem_foreign]
  constructor
  · rintro ⟨hn, (_ | j), hj, rfl⟩
    · refine ⟨hn, B.z, ?_, rfl⟩
      rcases B.mem.mp hj with rfl | rfl | rfl
      · exact B.xz
      · exact B.yz
      · exact (hn rfl).elim
    · exact ⟨hn, j, hj, rfl⟩
  · rintro ⟨hn, j, hj, rfl⟩
    exact ⟨hn, some j, hj, rfl⟩

/-- Only the labels of the ends of the base contribute. -/
theorem new_contacts (h : B.rainbow f) :
    k (fan T B.corners) (repeatAt f B.z) none = 2 := by
  refine le_antisymm ((card_le_card (t := {f B.x, f B.y}) ?_).trans card_le_two)
    (B.two_contacts h)
  intro c hc
  obtain ⟨hn, (_ | i), hi, rfl⟩ := mem_foreign.mp hc
  · exact (show False from hi).elim
  change f i ∈ _
  rcases B.mem.mp hi with rfl | rfl | rfl
  · simp
  · simp
  · exact (hn rfl).elim

theorem grow_exact (h : B.rainbow f) :
    (∑ j, k (fan T B.corners) (repeatAt f B.z) j) = (∑ i, k T f i) + 2 := by
  rw [Fintype.sum_option, B.new_contacts h, add_comm]
  simp only [k, B.old_contacts]

/-- The path inside the face, indexed backwards from the last insertion.
The original third corner is w n. The tips w 0 through w (n − 1) are
the new vertices. All of them have the original label, see the two
ends of the base and have exactly two contacts. -/
structure FacePath (f : V → C) (n : ℕ) (w : ℕ → V) : Prop where
  last : w 0 = B.z
  same : ∀ i ≤ n, f (w i) = f B.z
  distinct : ∀ i ≤ n, ∀ j ≤ n, w i = w j → i = j
  path : ∀ i ≤ n, ∀ j ≤ n, T.Adj (w i) (w j) ↔ i + 1 = j ∨ j + 1 = i
  covers : ∀ x, f x = f B.z → ∃ i ≤ n, w i = x
  single : ∀ x y, f x ≠ f B.z → f x = f y → x = y
  base : ∀ i ≤ n, T.Adj (w i) B.x ∧ T.Adj (w i) B.y
  only : ∀ i < n, ∀ x, T.Adj (w i) x → f x ≠ f B.z → x = B.x ∨ x = B.y
  contacts : ∀ i < n, k T f (w i) = 2

/-- At the start every label is a singleton. -/
theorem start_path : B.FacePath id 0 (fun _ => B.z) where
  last := rfl
  same _ _ := rfl
  distinct := by intros; omega
  path := by
    intro i hi j hj
    have := Nat.eq_zero_of_le_zero hi
    have := Nat.eq_zero_of_le_zero hj
    simp [show i = 0 by omega, show j = 0 by omega]
  covers x h := ⟨0, le_rfl, h.symm⟩
  single _ _ _ h := h
  base _ _ := ⟨B.xz.symm, B.yz.symm⟩
  only := by intros; omega
  contacts := by intros; omega

def longer (w : ℕ → V) : ℕ → Option V
  | 0 => none
  | i + 1 => some (w i)

/-- Keep the same base. The only old path vertex in the chosen face
is the previous tip, so this insertion extends the induced path. -/
theorem extend_path {w : ℕ → V} {n : ℕ} (h : B.rainbow f) (P : B.FacePath f n w) :
    B.child.FacePath (repeatAt f B.z) (n + 1) (longer w) := by
  have tip : B.child.z = none := B.insert_third
  have corner (i : ℕ) (hi : i ≤ n) : w i ∈ B.corners ↔ i = 0 := by
    constructor
    · intro mem
      have lbl := P.same i hi
      rcases B.mem.mp mem with e | e | e
      · exact (h.2.1 ((congrArg f e).symm.trans lbl)).elim
      · exact (h.2.2 ((congrArg f e).symm.trans lbl)).elim
      exact P.distinct i hi 0 (Nat.zero_le _) (e.trans P.last.symm)
    · rintro rfl
      rw [P.last]
      exact B.cz
  refine ⟨tip.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tip]
    rintro (_ | i) hi
    · rfl
    exact P.same i (Nat.le_of_succ_le_succ hi)
  · rintro (_ | i) hi (_ | j) hj e
    · rfl
    · cases e
    · cases e
    exact congrArg Nat.succ (P.distinct i (by omega) j (by omega) (Option.some.inj e))
  · rintro (_ | i) hi (_ | j) hj
    · exact ⟨fun h => h.elim, by omega⟩
    · change w j ∈ B.corners ↔ _
      rw [corner j (by omega)]
      omega
    · change w i ∈ B.corners ↔ _
      rw [corner i (by omega)]
      omega
    change T.Adj (w i) (w j) ↔ _
    rw [P.path i (by omega) j (by omega)]
    omega
  · rw [tip]
    rintro (_ | x) hx
    · exact ⟨0, by omega, rfl⟩
    obtain ⟨i, hi, e⟩ := P.covers x hx
    exact ⟨i + 1, by omega, congrArg some e⟩
  · rw [tip]
    rintro (_ | x) (_ | y) ne eq
    · rfl
    · exact (ne rfl).elim
    · exact (ne eq).elim
    exact congrArg some (P.single x y ne eq)
  · rintro (_ | i) hi
    · exact ⟨B.cx, B.cy⟩
    exact P.base i (by omega)
  · rw [tip]
    rintro (_ | i) hi (_ | x) edge ne
    · exact (ne rfl).elim
    · rcases B.mem.mp edge with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      exact (ne rfl).elim
    · exact (ne rfl).elim
    exact (P.only i (by omega) x edge ne).imp (congrArg some) (congrArg some)
  · rintro (_ | i) hi
    · exact B.new_contacts h
    change k _ _ (some (w i)) = 2
    rw [k, B.old_contacts]
    exact P.contacts i (by omega)

end Tile

/-- Once a reaches q, each further insertion contributes two contacts. -/
theorem repeat_exact {a q : ℕ} (hq : 3 ≤ q) (ha : q ≤ a) :
    ∃ (W D : Type) (_ : Fintype W) (_ : Fintype D) (U : SimpleGraph W)
        (B : Tile U) (g : W → D),
      Fintype.card W = a ∧ Fintype.card D = q ∧ Parts U g ∧ B.rainbow g ∧
        (∃ w, B.FacePath g (a - q) w) ∧
        (∑ i, k U g i) + 12 = 2 * a + 4 * q := by
  induction a, ha using Nat.le_induction with
  | base =>
    obtain ⟨W, _, U, B, hc, _, _⟩ := stacked hq
    refine ⟨W, W, inferInstance, inferInstance, U, B, id, hc, hc, singleton_parts U,
      ⟨B.edge.ne, B.xz.ne, B.yz.ne⟩, ⟨_, by rw [Nat.sub_self]; exact B.start_path⟩, ?_⟩
    simp_rw [k_id]
    have := B.S.size
    omega
  | succ a hle ih =>
    obtain ⟨W, D, _, _, U, B, g, hw, hd, P, hr, ⟨w, path⟩, hl⟩ := ih
    refine ⟨Option W, D, inferInstance, inferInstance, _, B.child, repeatAt g B.z,
      Fintype.card_option.trans (congrArg (· + 1) hw), hd, P.repeatAt B.cz,
      B.child_rainbow hr, ⟨Tile.longer w, ?_⟩, ?_⟩
    · rw [show a + 1 - q = a - q + 1 by omega]
      exact B.extend_path hr path
    rw [B.grow_exact hr]
    omega

end SimpleGraph.Contacts
