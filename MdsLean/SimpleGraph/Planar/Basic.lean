/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic
import MdsLean.SimpleGraph.Minor.Defs
import MdsLean.SimpleGraph.Minor.Density

/-!
# Planar Graphs

We introduce a predicate `IsPlanar G` for simple graphs, defined via
Wagner's theorem (forbidden minors characterization).

The equivalence with a spanning plane triangulation for graphs on at
least three vertices is proved in `MdsLean.Contacts.Planarity`.
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace SimpleGraph

variable {V : Type*}

/-- A graph `G` is planar if it contains neither `K₅` nor `K₃,₃` as a minor.
This is the forbidden-minors characterization of planarity (Wagner's theorem).

By Wagner's theorem, a finite graph is planar (embeddable in the plane without
edge crossings) if and only if it has no `K₅` minor and no `K₃,₃` minor. -/
def IsPlanar (G : SimpleGraph V) : Prop := G.IsK5MinorFree ∧ G.IsK33MinorFree

/-! ### Subgraph closure -/

/-- Planarity is closed under taking subgraphs: if `G` is planar and `H` is a
subgraph of `G` (i.e. `H` has fewer edges), then `H` is planar. -/
theorem IsPlanar.mono {G H : SimpleGraph V} (hG : IsPlanar G)
    (hle : LE.le H G) : IsPlanar H :=
  ⟨IsHMinorFree.minor hG.1 (IsMinor.of_subgraph hle),
   IsHMinorFree.minor hG.2 (IsMinor.of_subgraph hle)⟩

/-! ### Planarity of induced subgraphs -/

/-- Planarity is inherited by induced subgraphs: if `G` is planar, then
`G.induce s` (on the subtype `{v // v ∈ s}`) is also planar.

**Proof:** `G.induce s` is a minor of `G` (by `induce_isMinor`), so both
K₅-minor-freeness and K₃,₃-minor-freeness transfer via `IsHMinorFree.minor`. -/
theorem IsPlanar.induce {G : SimpleGraph V} (hG : IsPlanar G) (s : Set V) :
    IsPlanar (G.induce s) :=
  ⟨IsHMinorFree.minor hG.1 (induce_isMinor G s),
   IsHMinorFree.minor hG.2 (induce_isMinor G s)⟩

end SimpleGraph
