-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- lean --run tools/Closed.lean LIST MODULE SETS, called by check.sh. It loads the compiled module as data. Sets.X.Closed has to prove
Readable.IsPublished .x Sets.X.rooms, and the page's names have to be the sets'. A program may reach no partial, opaque or, by an attribute, swapped definition of the modules that LIST names. -/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let list :: root :: sets := args | return 2
  let ours ← IO.FS.lines list
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {}
  let home (n : Name) := (env.getModuleIdxFor? n).elim .anonymous (env.header.modules[·.toNat]!.module)
  if let .str set@(.str _ x) "Closed" := root.toName then
    let named (x : String) := `Statements.Published |>.str x.decapitalize
    let some (.inductInfo names) := env.find? `Statements.Published | throw (IO.userError "no names")
    unless names.ctors.isPerm (sets.map named) do throw (IO.userError s!"the page names {names.ctors}")
    let some (.thmInfo t) := env.find? (set ++ `closed) | throw (IO.userError "no theorem closed")
    unless t.type == mkApp2 (mkConst `Readable.IsPublished) (mkConst (named x)) (mkConst (set ++ `rooms)) ∧
      home `Readable.IsPublished == `Proofs.Family.IsPublished ∧ home (set ++ `rooms) == set ++ `Rooms do throw (IO.userError "another statement")
    return 0
  let mut stack := #[`main]
  let mut seen : Std.HashSet Name := {}
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if seen.contains name || !ours.contains (home name).toString then continue
    seen := seen.insert name
    let some c := env.find? name | throw (IO.userError s!"unknown constant {name}")
    if c matches .opaqueInfo _ || c.isUnsafe || (Compiler.getImplementedBy? env name).isSome || isExtern env name then
      throw (IO.userError s!"{name} isn't compiled from its definition")
    if let .defnInfo v := c then stack := stack ++ v.value.getUsedConstants
  return 0
