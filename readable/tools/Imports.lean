-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- lean --run tools/Imports.lean LIST, called by check.sh. For the modules that LIST names and all under them, outside Lean and Lake's packages: name, compiled file, imports. -/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let [list] := args | return 2
  let root ← findSysroot
  initSearchPath root
  let mut stack := (← IO.FS.lines list).map (·.toName)
  let mut seen : NameSet := {}
  while !stack.isEmpty do
    let m := stack.back!
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    let file ← findOLean m
    if (file.toString.splitOn "/lean/.lake/packages/").length > 1 || root.components.isPrefixOf file.components then continue
    let imports := (← readModuleData file).1.imports.map (·.module)
    IO.println s!"{m}\t{file}\t{" ".intercalate (imports.toList.map toString)}"
    stack := stack ++ imports
  return 0
