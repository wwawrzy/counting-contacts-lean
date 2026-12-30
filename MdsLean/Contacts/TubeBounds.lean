/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.TubesSeven
import MdsLean.Contacts.TubesEight
import MdsLean.Contacts.TubesNine
import MdsLean.Contacts.TubesTen
import MdsLean.Contacts.ElevenShort
import MdsLean.Contacts.ElevenDouble
import MdsLean.Contacts.ElevenLong

/-!
# Completing the intermediate degree constructions

Write a for the number of vertices required at the threshold. In the
first four cases one of six progressions supplies the example. For
threshold eleven their periods divide 36. These bounds on q are
sufficient for the constructions and need not be best possible.
-/

open Finset
noncomputable section

namespace SimpleGraph.Contacts

variable {V C : Type*}

theorem seven_tubes {q : ℕ} (hq : 34 ≤ q) :
    SingleHigh 7 q ((3 * q - 12) / 4) := by
  let a := (3 * q - 12) / 4
  have ha : 22 ≤ a := by omega
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨
      a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h|h|h|h|h|h
  · exact Tubes7.start24_6.pad ((a - 24) / 6) (by decide) (by omega) (by omega)
  · exact Tubes7.start19_6.pad ((a - 19) / 6) (by decide) (by omega) (by omega)
  · exact Tubes7.start20_6.pad ((a - 20) / 6) (by decide) (by omega) (by omega)
  · exact Tubes7.start27_6.pad ((a - 27) / 6) (by decide) (by omega) (by omega)
  · exact Tubes7.start10_6.pad ((a - 10) / 6) (by decide) (by omega) (by omega)
  · exact Tubes7.start17_6.pad ((a - 17) / 6) (by decide) (by omega) (by omega)

theorem eight_tubes {q : ℕ} (hq : 31 ≤ q) :
    SingleHigh 8 q ((3 * q - 12) / 5) := by
  let a := (3 * q - 12) / 5
  have ha : 16 ≤ a := by omega
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨
      a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h|h|h|h|h|h
  · exact Tubes8.start12_6.pad ((a - 12) / 6) (by decide) (by omega) (by omega)
  · exact Tubes8.start19_6.pad ((a - 19) / 6) (by decide) (by omega) (by omega)
  · exact Tubes8.start14_6.pad ((a - 14) / 6) (by decide) (by omega) (by omega)
  · exact Tubes8.start21_6.pad ((a - 21) / 6) (by decide) (by omega) (by omega)
  · exact Tubes8.start10_6.pad ((a - 10) / 6) (by decide) (by omega) (by omega)
  · exact Tubes8.start17_6.pad ((a - 17) / 6) (by decide) (by omega) (by omega)

theorem nine_tubes {q : ℕ} (hq : 40 ≤ q) :
    SingleHigh 9 q ((3 * q - 12) / 6) := by
  let a := (3 * q - 12) / 6
  have ha : 18 ≤ a := by omega
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨
      a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h|h|h|h|h|h
  · exact Tubes9.start12_6.pad ((a - 12) / 6) (by decide) (by omega) (by omega)
  · exact Tubes9.start19_6.pad ((a - 19) / 6) (by decide) (by omega) (by omega)
  · exact Tubes9.start14_6.pad ((a - 14) / 6) (by decide) (by omega) (by omega)
  · exact Tubes9.start21_6.pad ((a - 21) / 6) (by decide) (by omega) (by omega)
  · exact Tubes9.start16_6.pad ((a - 16) / 6) (by decide) (by omega) (by omega)
  · exact Tubes9.start23_6.pad ((a - 23) / 6) (by decide) (by omega) (by omega)

theorem ten_tubes {q : ℕ} (hq : 88 ≤ q) :
    SingleHigh 10 q ((3 * q - 12) / 7) := by
  let a := (3 * q - 12) / 7
  have ha : 36 ≤ a := by omega
  have h : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨
      a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases h with h|h|h|h|h|h
  · exact Tubes10.start30_6.pad ((a - 30) / 6) (by decide) (by omega) (by omega)
  · exact Tubes10.start31_6.pad ((a - 31) / 6) (by decide) (by omega) (by omega)
  · exact Tubes10.start32_6.pad ((a - 32) / 6) (by decide) (by omega) (by omega)
  · exact Tubes10.start39_6.pad ((a - 39) / 6) (by decide) (by omega) (by omega)
  · exact Tubes10.start22_6.pad ((a - 22) / 6) (by decide) (by omega) (by omega)
  · exact Tubes10.start41_6.pad ((a - 41) / 6) (by decide) (by omega) (by omega)

theorem eleven_residues (a : ℕ) :
    a % 6 = 0 ∨ a % 6 = 2 ∨ a % 6 = 5 ∨ a % 9 = 0 ∨
    a % 12 = 10 ∨ a % 12 = 7 ∨ a % 12 = 1 ∨ a % 12 = 4 ∨
    a % 18 = 3 ∨ a % 18 = 15 := by
  have h : ∀ i : Fin 36, i.val % 6 = 0 ∨ i.val % 6 = 2 ∨ i.val % 6 = 5 ∨ i.val % 9 = 0 ∨
      i.val % 12 = 10 ∨ i.val % 12 = 7 ∨ i.val % 12 = 1 ∨ i.val % 12 = 4 ∨
      i.val % 18 = 3 ∨ i.val % 18 = 15 := by decide +kernel
  simpa only [Nat.mod_mod_of_dvd a (by decide : 6 ∣ 36),
    Nat.mod_mod_of_dvd a (by decide : 9 ∣ 36), Nat.mod_mod_of_dvd a (by decide : 12 ∣ 36),
    Nat.mod_mod_of_dvd a (by decide : 18 ∣ 36)] using h ⟨a % 36,Nat.mod_lt _ (by decide)⟩

theorem eleven_tubes {q : ℕ} (hq : 84 ≤ q) :
    SingleHigh 11 q ((3 * q - 18) / 8) := by
  let a := (3 * q - 18) / 8
  have ha : 29 ≤ a := by omega
  have h := eleven_residues a
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact Tubes11.start12_6.pad ((a - 12) / 6) (by decide) (by omega) (by omega)
  · exact Tubes11.start14_6.pad ((a - 14) / 6) (by decide) (by omega) (by omega)
  · exact Tubes11.start23_6.pad ((a - 23) / 6) (by decide) (by omega) (by omega)
  · exact Tubes11.start18_9.pad ((a - 18) / 9) (by decide) (by omega) (by omega)
  · exact Tubes11.start22_12.pad ((a - 22) / 12) (by decide) (by omega) (by omega)
  · exact Tubes11.start31_12.pad ((a - 31) / 12) (by decide) (by omega) (by omega)
  · exact Tubes11.start37_12.pad ((a - 37) / 12) (by decide) (by omega) (by omega)
  · exact Tubes11.start40_12.pad ((a - 40) / 12) (by decide) (by omega) (by omega)
  · exact Tubes11.start21_18.pad ((a - 21) / 18) (by decide) (by omega) (by omega)
  · exact Tubes11.start33_18.pad ((a - 33) / 18) (by decide) (by omega) (by omega)

end SimpleGraph.Contacts
