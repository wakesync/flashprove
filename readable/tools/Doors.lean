-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- lean --run tools/Doors.lean LIST, called by check.sh: names, for tools/pinned.txt, what makes a door, an intake of files, a reading of slots or a mark in these modules. -/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let kinds := [`KL.Door, `KL.Final.Intake, `KL.Klv.SlotsRead, `KL.Main.Built]
  for m in ← IO.FS.lines args.head! do for c in (← readModuleData (← findOLean m.toName)).1.constants do
    let used := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    if used.contains `KL.Door.opened || kinds.any fun k => c.type.getForallBody.isConstOf k || [`mk, `mk._flat_ctor].any (used.contains <| k ++ ·) then IO.println s!"pin door {c.name}"
