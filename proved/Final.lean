-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Part of check.sh, on the compiled modules that it names. It loads no syntax of theirs. -/
import Lean
open Lean

/-- What the guarantees and the compiled lower rest on. -/
def walk (names : Array Name) : IO Unit := do
  let env ← importModules (names.map ({ module := · })) {}
  let home (n : Name) := (env.getModuleIdxFor? n).elim "" (env.header.moduleNames[·]!.toString)
  let ours := (env.header.moduleNames.zip env.header.moduleData).flatMap fun (m, d) => if m.getRoot == `FV then d.constNames else #[]
  let stated (m : String) := m.startsWith "FV.Top" || m ∈ ["FV.Given", "FV.Sound.Note"]
  let mut faults : Array String := #[]
  let mut told : NameSet := {}
  for n in ours do
    let c := (env.find? n).get!
    -- Lean compiles a partial def, and well-founded recursion, through an unsafe copy that it makes itself. check.sh refuses such names in the text.
    let copy (n : Name) := n matches .str _ "_unsafe_rec" || n matches .str _ "_impl" && env.find? n.getPrefix matches some (.opaqueInfo _)
    if c.isUnsafe && !copy n then faults := faults.push s!"{n} is unsafe"
    if (Compiler.getImplementedBy? env n).any fun m => !(copy m && m.getPrefix == n) then faults := faults.push s!"{n} has implemented_by"
    if isExtern env n || (getExportNameFor? env n).isSome || hasInitAttr env n then faults := faults.push s!"{n} has extern, export or init"
    if n.getPrefix matches .str _ "kind" && !(c matches .opaqueInfo _) then faults := faults.push s!"{n} isn't opaque"
    if c.isAxiom then faults := faults.push s!"{n} is an axiom"
    if stated (home n) then
      for m in if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet do
        let h := home m
        told := told.insert m
        if h.startsWith "FV." && !stated h && h ∉ ["FV.Gen.Types", "FV.Gen.Funs", "FV.Lower", "FV.Lower.Digits", "FV.Lower.Judge", "FV.Lower.Note", "FV.Lower.Twin"] then faults := faults.push s!"{n} is stated with {m} of {h}"
  let called ← IO.FS.lines "out/alike/called"  -- alike.sh writes it.
  for n in called do unless told.contains n.toName do faults := faults.push s!"bin/ takes {n}, of which nothing is stated"
  if called.isEmpty then faults := faults.push "bin/ takes nothing"
  -- Every declaration counts, since a csimp lemma changes the compiled code though no theorem mentions it.
  let mut seen : Std.HashSet Name := .ofArray ours
  let mut todo := ours
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    for m in (env.find? n).get!.getUsedConstantsAsSet do
      if (env.find? m).all (·.isAxiom) && m ∉ allowed then faults := faults.push s!"{n} uses {m}"
      else unless seen.contains m do seen := seen.insert m; todo := todo.push m
  unless faults.isEmpty do throw (.userError ("\n".intercalate faults.toList))
  let tops := ours.filter fun n => stated (home n) && !n.isInternalDetail && (env.find? n).get!.isTheorem
  IO.println s!"walked {ours.size} declarations, {seen.size} with all that they use: no axiom but {allowed}; all {called.size} names that bin/ takes occur in these files' statements or definitions; stated: {tops}"

/-- The declarations go through Lean's kernel again, on top of the modules' other imports. The steps follow Lean's LeanChecker.lean (Apache-2.0). -/
unsafe def replay (names : Array Name) : IO Unit := do
  let data : Array ModuleData ← names.mapM fun m => do  -- The last part of a compiled file has all its declarations.
    let file ← findOLean m
    pure ((← readModuleDataParts (← (#[OLeanLevel.exported, .server, .private].map (·.adjustFileName file)).filterM (·.pathExists))).map (·.1)).back!
  let base ← importModules (((data.flatMap (·.imports)).filter (·.module ∉ names)).map ({ module := ·.module })) {}
  let news := (data.flatMap fun d => d.constNames.zip d.constants).filter (!base.contains ·.1)
  discard (base.replay (.ofArray news))
  IO.println s!"replayed {news.size} declarations of {names.size} files"

unsafe def main (words : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  (if words.head! == "walk" then walk else replay) (words.tail.toArray.map String.toName)
