/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.StartArc

/-!
# Subdividing an edge and joining both opposite corners

Inserting a new vertex in one incident face and flipping the old edge
puts the new vertex in the middle of the four-sided region. This operation
will be used both on an equator and between two split vertices.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

variable [Fintype V] {T : SimpleGraph V} {x y i j : V}

/-- The two incident triangles have distinct third corners. -/
structure Bisect (T : SimpleGraph V) (x y : V) where
  S : Sphere T
  edge : T.Adj x y
  diff : S.next x y ≠ S.next y x

namespace Bisect

variable (B : Bisect T x y)

def tile := Tile.mk B.S x y B.edge
def a := B.S.next x y
def b := B.S.next y x
def quad : Finset V := {x,y,B.a,B.b}

theorem xa : T.Adj x B.a := B.S.first B.edge
theorem ya : T.Adj y B.a := B.S.second B.edge
theorem xb : T.Adj x B.b := B.S.second B.edge.symm
theorem yb : T.Adj y B.b := B.S.first B.edge.symm
theorem ab : B.a ≠ B.b := B.diff

theorem mem : i ∈ B.quad ↔ i = x ∨ i = y ∨ i = B.a ∨ i = B.b := by simp [quad]

theorem card : B.quad.card = 4 := by
  simp [quad, card_insert_of_notMem,B.edge.ne,B.xa.ne,B.xb.ne,B.ya.ne,B.yb.ne,B.ab]

theorem front : B.tile.insertSphere.next (some x) (some y) = none := B.tile.insert_third

theorem back : B.tile.insertSphere.next (some y) (some x) = some B.b :=
  B.tile.retained fun h => B.xa.ne (h.2.trans B.tile.fw_y)

def flip : Flip (fan T B.tile.corners) (some x) (some y) where
  S := B.tile.insertSphere
  edge := B.edge
  diff := by rw [B.front,B.back]; simp
  fresh := by
    rw [B.front,B.back,fan_left,B.tile.mem]
    exact fun h => h.elim B.xb.ne.symm (fun g => g.elim B.yb.ne.symm B.ab.symm)

def graph := B.flip.graph
def sphere : Sphere B.graph := B.flip.sphere

theorem fa : B.flip.a = none := B.front
theorem fb : B.flip.b = some B.b := B.back

theorem old : B.graph.Adj (some i) (some j) ↔ T.Adj i j ∧ ¬ Flip.cut x y i j := by
  change ((fan T B.tile.corners).Adj (some i) (some j) ∧
    ¬ Flip.cut (some x) (some y) (some i) (some j)) ∨
    Flip.cut B.flip.a B.flip.b (some i) (some j) ↔ _
  simp [B.fa,Flip.cut]

theorem new_edge : B.graph.Adj none (some i) ↔ i ∈ B.quad := by
  change ((fan T B.tile.corners).Adj none (some i) ∧
    ¬ Flip.cut (some x) (some y) none (some i)) ∨
    Flip.cut B.flip.a B.flip.b none (some i) ↔ _
  rw [B.fa,B.fb,B.mem,fan_left,B.tile.mem]
  change ((i = x ∨ i = y ∨ i = B.a) ∧ _) ∨ _ ↔ _
  simp [Flip.cut,or_assoc]

theorem first_edge : B.graph.Adj (some x) none :=
  (B.new_edge.mpr (B.mem.mpr (.inl rfl))).symm

theorem first_left : B.sphere.next (some x) none = some B.a := by
  have ha : B.flip.S.next (some x) none = some B.a := congrArg some B.tile.bw_x
  exact B.flip.unchanged B.tile.cx ha (by simp [Flip.cut])
    (by simp [Flip.cut,B.xa.ne.symm,B.ya.ne.symm])

theorem first_right : B.sphere.next none (some x) = some B.b := by
  have hh := B.flip.step_ax
  rw [B.fa,B.fb] at hh
  exact hh

/-- The two opposite corners stay the same on the first half of the edge. -/
def again : Bisect B.graph (some x) none where
  S := B.sphere
  edge := B.first_edge
  diff := by rw [B.first_left,B.first_right]; exact mt Option.some.inj B.ab

theorem new_degree : (nbr B.graph none).card = 4 := by
  have he : nbr B.graph none = B.quad.image some := by
    ext i
    cases i <;> simp [B.new_edge]
  rw [he,card_image_of_injective _ (Option.some_injective V),B.card]

theorem old_degree (i : V) :
    (nbr B.graph (some i)).card = (nbr T i).card + if i = B.a ∨ i = B.b then 1 else 0 := by
  let L := (nbr T i).filter (fun j => ¬ Flip.cut x y i j)
  have he : nbr B.graph (some i) =
      if i ∈ B.quad then insert none (L.image some) else L.image some := by
    ext j
    split <;> cases j <;> simp_all [L,B.old,adj_comm (u := some i) (v := none),B.new_edge]
  have hc : (nbr B.graph (some i)).card = L.card + if i ∈ B.quad then 1 else 0 := by
    rw [he]
    split <;> simp [card_insert_of_notMem,card_image_of_injective _ (Option.some_injective V)]
  simp only [hc,B.mem]
  by_cases hx : i = x
  · subst i
    have hh : L = (nbr T x).erase y := by
      ext j; simp [L,Flip.cut,B.edge.ne,and_comm]
    simp only [hh,B.xa.ne,B.xb.ne,true_or,or_self,if_true,if_false,add_zero]
    exact card_erase_add_one (mem_nbr.mpr B.edge)
  by_cases hy : i = y
  · subst i
    have hh : L = (nbr T y).erase x := by
      ext j; simp [L,Flip.cut,B.edge.ne.symm,and_comm]
    simp only [hh,B.ya.ne,B.yb.ne,true_or,or_true,or_self,if_true,if_false,add_zero]
    exact card_erase_add_one (mem_nbr.mpr B.edge.symm)
  simp [L,Flip.cut,hx,hy]

end Bisect

end SimpleGraph.Contacts
