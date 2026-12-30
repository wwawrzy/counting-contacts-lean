/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.TubeTests
import MdsLean.Contacts.TubeRepeat

/-!
# Rotation certificates for threshold 7

A row is the cyclic list of neighbours of its zero-based index. Vertex
0 is a temporary cone point. A belt has one more cone point at the
other end. Each start theorem gives an infinite progression.
-/

-- The finite tests use a nested conjunction of decidable predicates.
set_option synthInstance.maxSize 512

noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Tubes7

def profile563454 : Fin 6 → ℕ := (#v[5,6,3,4,5,4] : Vector ℕ 6).get

theorem top563454_9 : Cap 7 true profile563454 15 9 := by
  refine RingCode.cap (n := 22)
    (#v[
        [1,6,5,4,3,2],
        [0,2,9,8,7,6],
        [0,3,12,10,11,9,1],
        [0,4,12,2],
        [0,5,13,12,3],
        [0,6,14,7,13,4],
        [0,1,7,14,5],
        [1,8,15,13,5,14,6],
        [1,9,18,16,17,15,7],
        [1,2,11,10,16,18,8],
        [2,12,20,19,16,9,11],
        [2,10,9],
        [2,3,4,13,19,20,10],
        [4,5,7,15,21,19,12],
        [5,6,7],
        [7,8,17,16,19,21,13],
        [8,18,9,10,19,15,17],
        [8,16,15],
        [8,9,16],
        [10,20,12,13,21,15,16],
        [10,12,19],
        [13,15,19]] : Vector (List (Fin 22)) 22).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 22) 6).get
    [7,8,9,10,12,13,15,16,19] ?_
  decide +kernel

theorem bot563454_9 : Cap 7 false (complement 7 profile563454) 15 9 := by
  refine RingCode.cap (n := 22)
    (#v[
        [1,2,3,4,5,6],
        [0,6,8,7,2],
        [0,1,7,3],
        [0,2,7,10,11,9,4],
        [0,3,9,13,12,5],
        [0,4,12,14,6],
        [0,5,14,12,8,1],
        [1,8,16,15,10,3,2],
        [1,6,12,17,18,16,7],
        [3,11,10,20,19,13,4],
        [3,7,15,16,20,9,11],
        [3,10,9],
        [4,13,17,8,6,14,5],
        [4,9,19,20,21,17,12],
        [5,12,6],
        [7,16,10],
        [7,8,18,17,20,10,15],
        [8,12,13,21,20,16,18],
        [8,17,16],
        [9,20,13],
        [9,10,16,17,21,13,19],
        [13,20,17]] : Vector (List (Fin 22)) 22).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 22) 6).get
    [7,8,9,10,12,13,16,17,20] ?_
  decide +kernel

theorem band563454_6 : Belt 7 profile563454 profile563454 8 6 := by
  refine RingCode.belt (n := 16)
    (#v[
        [1,2,3,4,5,6],
        [0,6,7,8,2],
        [0,1,8,3],
        [0,2,8,11,10,9,4],
        [0,3,9,12,13,5],
        [0,4,13,12,6],
        [0,5,12,14,7,1],
        [1,6,14,15,8],
        [1,7,15,11,3,2],
        [3,10,11,15,12,4],
        [3,11,9],
        [3,8,15,9,10],
        [4,9,15,14,6,5,13],
        [4,12,5],
        [6,12,15,7],
        [7,14,12,9,11,8]] : Vector (List (Fin 16)) 16).get
    0 15 (#v[1,2,3,4,5,6] : Vector (Fin 16) 6).get
    (#v[9,12,14,7,8,11] : Vector (Fin 16) 6).get true
    [] ?_
  decide +kernel

theorem start24_6 : Progression 7 36 24 8 6 :=
  top563454_9.progression bot563454_9 band563454_6

theorem top563454_11 : Cap 7 true profile563454 18 11 := by
  refine RingCode.cap (n := 25)
    (#v[
        [1,6,5,4,3,2],
        [0,2,9,8,7,6],
        [0,3,11,10,8,9,1],
        [0,4,11,2],
        [0,5,12,11,3],
        [0,6,14,13,12,4],
        [0,1,7,13,14,5],
        [1,8,16,17,15,13,6],
        [1,9,2,10,18,16,7],
        [1,2,8],
        [2,11,20,19,16,18,8],
        [2,3,4,12,21,20,10],
        [4,5,13,22,20,21,11],
        [5,14,6,7,15,22,12],
        [5,6,13],
        [7,17,16,19,23,22,13],
        [7,8,18,10,19,15,17],
        [7,16,15],
        [8,10,16],
        [10,20,24,22,23,15,16],
        [10,11,21,12,22,24,19],
        [11,12,20],
        [12,13,15,23,19,24,20],
        [15,19,22],
        [19,20,22]] : Vector (List (Fin 25)) 25).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 25) 6).get
    [7,8,10,11,12,13,15,16,19,20,22] ?_
  decide +kernel

theorem bot563454_2 : Cap 7 false (complement 7 profile563454) 6 2 := by
  refine RingCode.cap (n := 13)
    (#v[
        [1,2,3,4,5,6],
        [0,6,8,7,2],
        [0,1,7,3],
        [0,2,7,10,9,11,4],
        [0,3,11,9,12,5],
        [0,4,12,9,6],
        [0,5,9,7,8,1],
        [1,8,6,9,10,3,2],
        [1,6,7],
        [3,10,7,6,5,12,4,11],
        [3,7,9],
        [3,9,4],
        [4,9,5]] : Vector (List (Fin 13)) 13).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 13) 6).get
    [7,9] ?_
  decide +kernel

theorem start19_6 : Progression 7 30 19 8 6 :=
  top563454_11.progression bot563454_2 band563454_6

theorem top563454_12 : Cap 7 true profile563454 19 12 := by
  refine RingCode.cap (n := 26)
    (#v[
        [1,6,5,4,3,2],
        [0,2,9,8,7,6],
        [0,3,11,12,10,9,1],
        [0,4,11,2],
        [0,5,13,11,3],
        [0,6,8,14,13,4],
        [0,1,7,8,5],
        [1,8,6],
        [1,9,15,14,5,6,7],
        [1,2,10,16,17,15,8],
        [2,12,11,19,18,16,9],
        [2,3,4,13,19,10,12],
        [2,11,10],
        [4,5,14,20,21,19,11],
        [5,8,15,23,22,20,13],
        [8,9,17,16,22,23,14],
        [9,10,18,24,22,15,17],
        [9,16,15],
        [10,19,25,20,22,24,16],
        [10,11,13,21,20,25,18],
        [13,14,22,18,25,19,21],
        [13,20,19],
        [14,23,15,16,24,18,20],
        [14,15,22],
        [16,18,22],
        [18,19,20]] : Vector (List (Fin 26)) 26).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 26) 6).get
    [8,9,10,11,13,14,15,16,18,19,20,22] ?_
  decide +kernel

theorem start20_6 : Progression 7 31 20 8 6 :=
  top563454_12.progression bot563454_2 band563454_6

theorem start27_6 : Progression 7 40 27 8 6 :=
  top563454_12.progression bot563454_9 band563454_6

theorem top563454_2 : Cap 7 true profile563454 6 2 := by
  refine RingCode.cap (n := 13)
    (#v[
        [1,6,5,4,3,2],
        [0,2,7,8,9,6],
        [0,3,10,11,8,7,1],
        [0,4,10,2],
        [0,5,12,10,3],
        [0,6,8,10,12,4],
        [0,1,9,8,5],
        [1,2,8],
        [1,7,2,11,10,5,6,9],
        [1,8,6],
        [2,3,4,12,5,8,11],
        [2,10,8],
        [4,5,10]] : Vector (List (Fin 13)) 13).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 13) 6).get
    [8,10] ?_
  decide +kernel

theorem start10_6 : Progression 7 18 10 8 6 :=
  top563454_2.progression bot563454_2 band563454_6

theorem start17_6 : Progression 7 27 17 8 6 :=
  top563454_9.progression bot563454_2 band563454_6

end Tubes7

end SimpleGraph.Contacts
