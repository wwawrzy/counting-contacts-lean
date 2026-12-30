import LeanChecker.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
Independent kernel check. Run next to lakefile.toml after building the modules:
    lake env lean --run scripts/AuditContacts.lean
The optional argument is an output path for the direct dependency list.
By default the replay covers the compiled declarations in MdsLean/Contacts.
With --all-local (recommended for the standalone distribution), the replay
also covers every local library module imported by those files. In both
modes the axiom check follows transitive dependencies into the libraries.
-/

open Lean

def constantsUsed (ci : ConstantInfo) : NameSet := Id.run do
  let mut result := ci.type.getUsedConstantsAsSet
  if let some body := ci.value? (allowOpaque := true) then
    for d in body.getUsedConstantsAsSet do result := result.insert d
  return result

def main (args : List String) : IO Unit := do
  let allLocal := args.contains "--all-local"
  let args := args.filter (· != "--all-local")
  if args.length > 1 then
    throw (IO.userError "usage: AuditContacts.lean [--all-local] [dependencies.tsv]")
  initSearchPath (← findSysroot)
  let mut modules : NameSet := {}
  let mut imports : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let folder : System.FilePath := "MdsLean/Contacts"
  let mut todo : Array Name := #[]
  for file in ← folder.readDir do
    if file.path.extension != some "lean" then continue
    let some stem := file.path.fileStem | throw (IO.userError s!"unexpected file {file.path}")
    todo := todo.push (Name.str `MdsLean.Contacts stem)
  while !todo.isEmpty do
    let mod := todo.back!
    todo := todo.pop
    if modules.contains mod then continue
    let path : System.FilePath := (mod.toString.replace "." "/") ++ ".lean"
    unless ← path.pathExists do throw (IO.userError s!"missing source {mod}")
    modules := modules.insert mod
    let (data, _) ← readModuleData (← findOLean mod)
    for i in data.imports do
      imports := imports.insert i.module
      if allLocal && (`MdsLean).isPrefixOf i.module then todo := todo.push i.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if ci.isAxiom then throw (IO.userError s!"unexpected local axiom {ci.name}")
      if let some prev := decls[ci.name]? then
        if let .thmInfo old := prev then
          if let .thmInfo fresh := ci then
            if old.type == fresh.type && old.levelParams == fresh.levelParams &&
                old.all == fresh.all then continue
        throw (IO.userError s!"duplicate declaration {ci.name}")
      decls := decls.insert ci.name ci
  if decls.isEmpty then throw (IO.userError "no declarations")
  let checkedRoot := if allLocal then `MdsLean else `MdsLean.Contacts
  let mut base : Array Import := #[]
  for mod in imports do
    if modules.contains mod then continue
    if checkedRoot.isPrefixOf mod then throw (IO.userError s!"missing source {mod}")
    base := base.push { module := mod }
  let env ← importModules base {}
  for mod in env.header.moduleNames do
    if checkedRoot.isPrefixOf mod then throw (IO.userError s!"unexpected import {mod}")
  let checked ← env.replay' decls
  let kernel := checked.toKernelEnv
  let mut ax : CollectAxioms.State := {}
  let mut deps := ""
  for (name, ci) in decls do
    let some found := kernel.find? name | throw (IO.userError s!"unchecked declaration {name}")
    unless found.type == ci.type do throw (IO.userError s!"type mismatch {name}")
    ax := ((CollectAxioms.collect name).run checked).run ax |>.2
    if args.length == 1 then
      let ds := (constantsUsed ci).toList.filter (fun n => decls.contains n)
      deps := deps ++ String.intercalate "\t" ((name :: ds).map toString) ++ "\n"
  for a in ax.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw (IO.userError s!"unapproved transitive axiom {a}")
  if let [path] := args then IO.FS.writeFile path deps
  IO.println s!"Kernel replay passed: {modules.toList.length} modules, {decls.size} safe declarations."
  IO.println s!"All transitive axioms: {ax.axioms.toList}"
