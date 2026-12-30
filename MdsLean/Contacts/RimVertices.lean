/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.Contacts.Port

/-!
# Vertex types used when gluing two punctured spheres

Puncture.disk is defined over an arbitrary vertex type. Use its same
enumeration of the remaining vertices when specializing to a concrete
finite type, where additional decision procedures are available.
-/

open Finset
open scoped Classical
noncomputable section

namespace SimpleGraph.Contacts

namespace RimVertices

open Puncture

scoped instance (priority := 1500) restFintype {V : Type} [Fintype V] (o : V) :
    Fintype (Rest o) := inferInstance

end RimVertices

end SimpleGraph.Contacts
