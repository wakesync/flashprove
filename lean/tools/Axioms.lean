-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- lean --run tools/Axioms.lean LIST ROOT, called by check.sh. It loads the compiled module ROOT as data and looks at each constant of the
loaded modules that the file LIST names. It fails if one, or the compiled body of a partial or recursive one, rests on an axiom beside Lean's three, if the kernel refuses such a body,
if a module has a rule for another's syntax, makes another's constant an instance, renames one, or swaps one without an equation.
Lines that begin with "pin" name opaque constants (not the numbers in proofs of Sets), new syntax, coercions, instances on outside types, kinds of entries, and what statements take from proofs (../readable/tools/pinned.txt). -/
import Lean
open Lean Elab

def uses (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => v.all.toArray
    | _ => #[]

partial def bare (e : Expr) : Expr := e.replace fun
  | .mdata _ b => some (bare b) | .const n ls => (Compiler.isUnsafeRecName? n).map (.const · ls) | _ => none

def main (args : List String) : IO UInt32 := do
  let [list, root] := args | return 2
  let ours := Std.HashSet.ofArray (← IO.FS.lines list)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {}
  let home (n : Name) := (env.getModuleIdxFor? n).elim .anonymous (env.header.modules[·.toNat]!.module)
  let among (l : String) (m : Name) := (l.splitOn " ").contains m.getRoot.toString
  let proofs := among "Proofs RustProofs Protocol Prover Direct Chain Dyadic Floats Mixed Modular Third Gauge Conform Top Certified Emit Certs Consts Lots Run Sets"
  let stated (m : Name) := among "Theorems" m || m == `RustSpec.Theorems
  let tops := [`Top, `TopTwin, `TopRooms, `Emit.Guarantee, `Emit.Same, `Proofs.Bridge.Boxes] ++ [`IsPublished, `Joined, `Programs].map (`Proofs.Family ++ ·)
  let mut stack := #[]
  let mut seen : Std.HashSet Name := {}
  let mut used := #[]
  for m in env.header.moduleNames, data in env.header.moduleData, i in [0:env.header.moduleNames.size] do
    unless ours.contains m.toString do continue
    IO.println s!"module {m}"
    let no (why : String) : IO Unit := throw (IO.userError s!"{m}: {why}")
    let val {α} : ScopedEnvExtension.Entry α → α | .global a | .scoped _ a => a
    for e in macroAttribute.ext.ext.getModuleEntries env i ++ Term.termElabAttribute.ext.ext.getModuleEntries env i ++
        Command.commandElabAttribute.ext.ext.getModuleEntries env i ++ Tactic.tacticElabAttribute.ext.ext.getModuleEntries env i do
      if home (val e).key != m || (← Parser.builtinSyntaxNodeKindSetRef.get).contains (val e).key then no s!"a rule for {(val e).key}"
    for e in Meta.instanceExtension.ext.getModuleEntries env i do
      unless (val e).globalName?.any (home · == m) do no s!"the instance {(val e).val}"
      if ((val e).globalName?.bind env.find?).all (fun c => let t := c.type.getForallBody
        t.getUsedConstants.all (fun n => !ours.contains (home n).toString) || t.getAppFn.constName.toString.startsWith "Coe") then IO.println s!"pin instance {(val e).val}"
    for e in aliasExtension.getModuleEntries env i do if e.1.getString! != e.2.getString! then no s!"the name {e.1}"
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i do
      unless (env.find? (val e).thmName).any fun c => c.isTheorem && c.type.eq?.any fun (_, a, b) => a.isConstOf (val e).fromDeclName && b.isConstOf (val e).toDeclName do
        no s!"the swap of {(val e).fromDeclName}"
    for (e, _) in data.entries do IO.println s!"pin entries {privateToUserName e}"
    for e in Meta.unificationHintExtension.ext.getModuleEntries env i do IO.println s!"pin hint {(val e).val}"
    for e in Parser.parserExtension.ext.getModuleEntries env i do
      if let .parser kind n _ := val e then if kind != `tactic then IO.println s!"pin syntax {kind} {n} {hash ((env.find? n).bind (·.value?))}"
    if among "Statements RustSpec" m || stated m && !data.constants.isEmpty then
      for x in data.imports.map (·.module) do if stated x || proofs x && !(stated m && among "Proofs RustProofs" x) then IO.println s!"pin takes {m} import {x}"
    for c in data.constants do
      if among "Statements Theorems RustSpec" m || tops.contains m && !c.name.isInternalDetail then
        for n in if c.isTheorem then c.type.getUsedConstants else c.getUsedConstantsAsSet.toArray do
          if proofs (home n) && home n != m then IO.println s!"pin takes {m} {n}"
      if c matches .opaqueInfo _ && !(among "Sets" m && (privateToUserName c.name).isInternal && c.type.isAppOf ``Subtype) then IO.println s!"pin opaque {c.name}"
      if let some base := Compiler.isUnsafeRecName? c.name then
        let (.defnInfo v, some b, true) := (c, env.find? base, c.isPartial) | no s!"the copy of {base}"
        let value := bare v.value
        let noted := (Structural.eqnInfoExt.find? env base).map (·.value) <|> (WF.eqnInfoExt.find? env base).map (·.value) <|>
          (PartialFixpoint.eqnInfoExt.find? env base).map (·.value)
        unless b matches .opaqueInfo _ || noted.any fun x => bare x == value || Kernel.isDefEqGuarded env {} (bare x) value do no s!"another body of {base}"
        if let .error _ := env.toKernelEnv.addDeclCore 0 100000 (.defnDecl (mkDefinitionValEx (base ++ `again) v.levelParams b.type value .abbrev .safe [])) none then
          no s!"the body of {base}"
        stack := stack ++ value.getUsedConstants
      let swapped := (Compiler.getImplementedBy? env c.name).isSome || isExtern env c.name || (getExportNameFor? env c.name).isSome || isIOUnitInitFn env c.name || hasInitAttr env c.name
      let kind := if c.isUnsafe || c.isPartial then "unsafe" else if swapped then "swapped" else if c matches .opaqueInfo _ then "opaque" else if c.isTheorem then "theorem" else "name"
      IO.println s!"{kind} {c.name}"
      if c.isAxiom then throw (IO.userError s!"{m} declares the axiom {c.name}")
    let safe := data.constants.filter fun c => !c.isUnsafe && !c.isPartial
    seen := seen.insertMany ((safe.map (·.name)).filter (home · == m))
    used := used.push (Task.spawn fun _ => safe.foldl (·.insertMany <| uses ·) ({} : Std.HashSet Name))
  let count := seen.size
  for t in used do stack := stack ++ t.get.toArray.filter (!seen.contains ·)
  let mut found := #[]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some c := env.find? name | throw (IO.userError s!"unknown constant {name}")
      stack := stack ++ uses c
      if c.isAxiom then found := found.push name
  IO.println s!"axioms {root}: {count} constants, over {seen.size}, rest on {(found.qsort Name.lt).toList}"
  return if found.all [``propext, ``Classical.choice, ``Quot.sound].contains then 0 else 1
