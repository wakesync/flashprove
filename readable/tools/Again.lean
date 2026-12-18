-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- lean --run tools/Again.lean MODULE FILE, called by check.sh. FILE is the module compiled again, without proofs and without its imports of proofs: it has to state the same. -/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let [module, file] := args | return 2
  initSearchPath (← findSysroot)
  let said (f : System.FilePath) := return (← readModuleData f).1.constants.map fun c => (c.name, c.levelParams, c.type, if c.isTheorem then none else c.value? true)
  let (built, again) := (← said (← findOLean module.toName), ← said file)
  let odd := again.filter (!built.contains ·) ++ built.filter fun c => !c.1.isInternalDetail && !again.contains c
  IO.println s!"{module} {odd.map (·.1)}"
  return 0
