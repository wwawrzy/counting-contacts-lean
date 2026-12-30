/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.TubeTests
import MdsLean.Contacts.TubeRepeat

/-!
# Rotation certificates for threshold 9

A row is the cyclic list of neighbours of its zero-based index. Vertex
0 is a temporary cone point. A belt has one more cone point at the
other end. Each start theorem gives an infinite progression.
-/

-- The finite tests use a nested conjunction of decidable predicates.
set_option synthInstance.maxSize 512

noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Tubes9

def profile755655 : Fin 6 → ℕ := (#v[7,5,5,6,5,5] : Vector ℕ 6).get

theorem top755655_2 : Cap 9 true profile755655 9 2 := by
  refine RingCode.cap (n := 16)
    (#v[
        [1,6,5,4,3,2],
        [0,2,11,9,10,8,7,6],
        [0,3,12,9,11,1],
        [0,4,13,9,12,2],
        [0,5,14,8,9,13,3],
        [0,6,15,8,14,4],
        [0,1,7,8,15,5],
        [1,8,6],
        [1,10,9,4,14,5,15,6,7],
        [1,11,2,12,3,13,4,8,10],
        [1,9,8],
        [1,2,9],
        [2,3,9],
        [3,4,9],
        [4,5,8],
        [5,6,8]] : Vector (List (Fin 16)) 16).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 16) 6).get
    [8,9] ?_
  decide +kernel

theorem bot755655_4 : Cap 9 false (complement 9 profile755655) 13 4 := by
  refine RingCode.cap (n := 20)
    (#v[
        [1,2,3,4,5,6],
        [0,6,7,8,2],
        [0,1,8,7,10,9,3],
        [0,2,9,12,11,13,4],
        [0,3,13,11,14,5],
        [0,4,14,11,15,16,6],
        [0,5,16,15,17,7,1],
        [1,6,17,15,18,9,10,2,8],
        [1,7,2],
        [2,10,7,18,15,19,11,12,3],
        [2,7,9],
        [3,12,9,19,15,5,14,4,13],
        [3,9,11],
        [3,11,4],
        [4,11,5],
        [5,11,19,9,18,7,17,6,16],
        [5,15,6],
        [6,15,7],
        [7,15,9],
        [9,15,11]] : Vector (List (Fin 20)) 20).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 20) 6).get
    [7,9,11,15] ?_
  decide +kernel

theorem band755655_6 : Belt 9 profile755655 profile755655 12 6 := by
  refine RingCode.belt (n := 20)
    (#v[
        [1,2,3,4,5,6],
        [0,6,7,8,2],
        [0,1,8,10,9,11,3],
        [0,2,11,9,13,12,4],
        [0,3,12,14,15,5],
        [0,4,15,14,16,17,6],
        [0,5,17,16,18,7,1],
        [1,6,18,16,19,8],
        [1,7,19,9,10,2],
        [2,10,8,19,12,13,3,11],
        [2,8,9],
        [2,9,3],
        [3,13,9,19,14,4],
        [3,9,12],
        [4,12,19,16,5,15],
        [4,14,5],
        [5,14,19,7,18,6,17],
        [5,16,6],
        [6,16,7],
        [7,16,14,12,9,8]] : Vector (List (Fin 20)) 20).get
    0 19 (#v[1,2,3,4,5,6] : Vector (Fin 20) 6).get
    (#v[9,12,14,16,7,8] : Vector (Fin 20) 6).get true
    [] ?_
  decide +kernel

theorem start12_6 : Progression 9 28 12 12 6 :=
  top755655_2.progression bot755655_4 band755655_6

theorem top755655_9 : Cap 9 true profile755655 23 9 := by
  refine RingCode.cap (n := 30)
    (#v[
        [1,6,5,4,3,2],
        [0,2,11,10,8,9,7,6],
        [0,3,12,10,11,1],
        [0,4,13,10,12,2],
        [0,5,16,14,15,13,3],
        [0,6,17,14,16,4],
        [0,1,7,18,17,5],
        [1,9,8,21,20,19,17,18,6],
        [1,10,24,22,23,20,21,7,9],
        [1,8,7],
        [1,11,2,12,3,13,22,24,8],
        [1,2,10],
        [2,3,10],
        [3,4,15,14,27,25,26,22,10],
        [4,16,5,17,28,25,27,13,15],
        [4,14,13],
        [4,5,14],
        [5,6,18,7,19,20,25,28,14],
        [6,7,17],
        [7,20,17],
        [7,21,8,23,22,29,25,17,19],
        [7,8,20],
        [8,24,10,13,26,25,29,20,23],
        [8,22,20],
        [8,10,22],
        [13,27,14,28,17,20,29,22,26],
        [13,25,22],
        [13,14,25],
        [14,17,25],
        [20,22,25]] : Vector (List (Fin 30)) 30).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 30) 6).get
    [7,8,10,13,14,17,20,22,25] ?_
  decide +kernel

theorem start19_6 : Progression 9 42 19 12 6 :=
  top755655_9.progression bot755655_4 band755655_6

theorem bot755655_6 : Cap 9 false (complement 9 profile755655) 17 6 := by
  refine RingCode.cap (n := 24)
    (#v[
        [1,2,3,4,5,6],
        [0,6,8,7,2],
        [0,1,7,10,9,11,3],
        [0,2,11,9,13,12,4],
        [0,3,12,15,14,5],
        [0,4,14,17,16,18,6],
        [0,5,18,16,7,8,1],
        [1,8,6,16,20,19,9,10,2],
        [1,6,7],
        [2,10,7,19,21,12,13,3,11],
        [2,7,9],
        [2,9,3],
        [3,13,9,21,19,22,14,15,4],
        [3,9,12],
        [4,15,12,22,19,23,16,17,5],
        [4,12,14],
        [5,17,14,23,19,20,7,6,18],
        [5,14,16],
        [5,16,6],
        [7,20,16,23,14,22,12,21,9],
        [7,16,19],
        [9,19,12],
        [12,19,14],
        [14,19,16]] : Vector (List (Fin 24)) 24).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 24) 6).get
    [7,9,12,14,16,19] ?_
  decide +kernel

theorem start14_6 : Progression 9 32 14 12 6 :=
  top755655_2.progression bot755655_6 band755655_6

theorem start21_6 : Progression 9 46 21 12 6 :=
  top755655_9.progression bot755655_6 band755655_6

theorem bot755655_8 : Cap 9 false (complement 9 profile755655) 21 8 := by
  refine RingCode.cap (n := 28)
    (#v[
        [1,2,3,4,5,6],
        [0,6,8,7,2],
        [0,1,7,8,9,10,3],
        [0,2,10,9,12,11,4],
        [0,3,11,13,14,5],
        [0,4,14,13,16,15,6],
        [0,5,15,18,17,8,1],
        [1,8,2],
        [1,6,17,19,20,21,9,2,7],
        [2,8,21,20,22,11,12,3,10],
        [2,9,3],
        [3,12,9,22,20,23,24,13,4],
        [3,9,11],
        [4,11,24,23,25,15,16,5,14],
        [4,13,5],
        [5,16,13,25,23,26,17,18,6],
        [5,13,15],
        [6,18,15,26,23,27,20,19,8],
        [6,15,17],
        [8,17,20],
        [8,19,17,27,23,11,22,9,21],
        [8,20,9],
        [9,20,11],
        [11,20,27,17,26,15,25,13,24],
        [11,23,13],
        [13,23,15],
        [15,23,17],
        [17,23,20]] : Vector (List (Fin 28)) 28).get
    0 (#v[1,2,3,4,5,6] : Vector (Fin 28) 6).get
    [8,9,11,13,15,17,20,23] ?_
  decide +kernel

theorem start16_6 : Progression 9 36 16 12 6 :=
  top755655_2.progression bot755655_8 band755655_6

theorem start23_6 : Progression 9 50 23 12 6 :=
  top755655_9.progression bot755655_8 band755655_6

end Tubes9

end SimpleGraph.Contacts
