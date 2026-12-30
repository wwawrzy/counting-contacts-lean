/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.RingCode

/-!
# The two- and three-cycle starting graphs

Index the first pole by 0, the nested cycles consecutively from 1, and
the last pole by the final index. The two edges to the next layer go
from position i to positions i and i+1. The lists are in cyclic order.
All rotation tests here are reduced by the Lean kernel.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

namespace Layers

def layers12 : Fin 12 → List (Fin 12) :=
  (#v[
    [1,5,4,3,2],
    [0,2,7,6,5],
    [0,3,8,7,1],
    [0,4,9,8,2],
    [0,5,10,9,3],
    [0,1,6,10,4],
    [1,7,11,10,5],
    [1,2,8,11,6],
    [2,3,9,11,7],
    [3,4,10,11,8],
    [4,5,6,11,9],
    [6,7,8,9,10]] : Vector (List (Fin 12)) 12).get

theorem valid12 : RingCode.Valid layers12 := by decide +kernel

def layers14 : Fin 14 → List (Fin 14) :=
  (#v[
    [1,6,5,4,3,2],
    [0,2,8,7,6],
    [0,3,9,8,1],
    [0,4,10,9,2],
    [0,5,11,10,3],
    [0,6,12,11,4],
    [0,1,7,12,5],
    [1,8,13,12,6],
    [1,2,9,13,7],
    [2,3,10,13,8],
    [3,4,11,13,9],
    [4,5,12,13,10],
    [5,6,7,13,11],
    [7,8,9,10,11,12]] : Vector (List (Fin 14)) 14).get

theorem valid14 : RingCode.Valid layers14 := by decide +kernel

def layers17 : Fin 17 → List (Fin 17) :=
  (#v[
    [1,5,4,3,2],
    [0,2,7,6,5],
    [0,3,8,7,1],
    [0,4,9,8,2],
    [0,5,10,9,3],
    [0,1,6,10,4],
    [1,7,12,11,10,5],
    [1,2,8,13,12,6],
    [2,3,9,14,13,7],
    [3,4,10,15,14,8],
    [4,5,6,11,15,9],
    [6,12,16,15,10],
    [6,7,13,16,11],
    [7,8,14,16,12],
    [8,9,15,16,13],
    [9,10,11,16,14],
    [11,12,13,14,15]] : Vector (List (Fin 17)) 17).get

theorem valid17 : RingCode.Valid layers17 := by decide +kernel

def layers18 : Fin 18 → List (Fin 18) :=
  (#v[
    [1,8,7,6,5,4,3,2],
    [0,2,10,9,8],
    [0,3,11,10,1],
    [0,4,12,11,2],
    [0,5,13,12,3],
    [0,6,14,13,4],
    [0,7,15,14,5],
    [0,8,16,15,6],
    [0,1,9,16,7],
    [1,10,17,16,8],
    [1,2,11,17,9],
    [2,3,12,17,10],
    [3,4,13,17,11],
    [4,5,14,17,12],
    [5,6,15,17,13],
    [6,7,16,17,14],
    [7,8,9,17,15],
    [9,10,11,12,13,14,15,16]] : Vector (List (Fin 18)) 18).get

theorem valid18 : RingCode.Valid layers18 := by decide +kernel

end Layers

end SimpleGraph.Contacts
