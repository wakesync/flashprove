-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- lean --run tools/Back.lean [MODULE], called by check.sh. It loads Proofs.Bridge.Back as data. No theorem named Back.* may reach an earlier theorem or its proof (Bridged.*, Proved.*, theorems of Theorems/ and Proofs/Earlier/Theorems/)
or, by any name, a theorem whose type is a statement of a page, and each has to use its premises. What the statements themselves reach, the black boxes with the proofs inside them, isn't counted; one exception is named below. It walks the modules that import such a theorem, and names what earlier statements take from proofs. -/
import Lean
open Lean

def idle (stated : Std.HashSet Expr) : Expr → Expr → Bool
  | .forallE _ d b _, .lam _ _ v _ => (stated.contains d && !v.hasLooseBVar 0) || idle stated b v
  | _, _ => false

def under (new : Bool) : Expr → Option Name
  | .forallE _ d b _ => under (new || d.constName?.any (·.getPrefix == `Statements.Surface.New)) b
  | .const n _ => if new && [`Statements.Stated, `Statements.Goal].contains n.getPrefix then some n else none
  | _ => none

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let root := (args.head?.map String.toName).getD `Proofs.Bridge.Back
  let env ← importModules #[{ module := root }, { module := `Proofs.Earlier.Theorems }] {}
  let back (n : Name) := n.getPrefix == `Back || n.getPrefix == `Statements.Back
  let ours := (env.header.moduleNames.zip env.header.moduleData).filter fun m => [`Proofs, `RustProofs, `Theorems, `RustSpec].contains m.1.getRoot || m.1 == root
  let earlier (m : Name) := [`Page, `Theorems].any (`Proofs.Earlier ++ · |>.isPrefixOf m)   -- what the earlier statements take from proofs, for tools/pinned.txt
  for (m, data) in ours do if earlier m then for c in data.constants do for n in if c.isTheorem then c.type.getUsedConstants else c.getUsedConstantsAsSet.toArray do
    if (env.getModuleIdxFor? n).any (env.header.moduleNames[·.toNat]! |> fun x => !earlier x && ("Proofs RustProofs Protocol Prover Direct Chain Dyadic Floats Mixed Modular Third Gauge Conform Top Certified Emit Certs Consts Lots Run Sets".splitOn " ").contains x.getRoot.toString) then IO.println s!"pin takes {m} {n}"
  let mut stated : Std.HashSet Expr := {}
  for (_, data) in ours do for c in data.constants do
    if [`Statements.Stated, `Statements.Goal, `Statements.Surface.New].contains c.name.getPrefix then stated := (stated.insert (.const c.name [])).insertMany c.value?.toArray
  let mut barred : Std.HashSet Name := {}
  let mut above : Std.HashSet Name := {}
  let mut stack := #[]
  for (m, data) in ours do for c in data.constants do
    if c.isTheorem && back c.name then stack := stack.push (c.name, c.name)
    else if c.isTheorem && ([`Bridged, `Proved].contains c.name.getRoot || m.getRoot == `Theorems || (`Proofs.Earlier.Theorems).isPrefixOf m || stated.contains c.type) then
      barred := barred.insert c.name; above := above.insert m
  for m in env.header.moduleNames, data in env.header.moduleData do
    if data.imports.any (above.contains ·.module) then above := above.insert m
  let count := stack.size
  let mut bad := 0
  for (t, _) in stack do
    let some c := env.find? t | return 2
    if idle stated c.type (c.value? true).get! then IO.println s!"{t} doesn't use a premise"; bad := bad + 1
  let (plain, other) := stack.partition fun (t, _) => (under false (env.find? t).get!.type).isSome
  IO.println s!"{plain.size} end in an earlier statement under a premise of the page; others: {other.map (·.1)}"
  barred := barred.erase `Statements.Bridge.renewal_old
  let mut seen : Std.HashSet Name := {}
  for (start, counts) in [(stack.flatMap fun (t, _) => ((env.find? t).get!.type.getUsedConstants.filter (!back ·)).map (·, t), false), (stack, true)] do
    let mut todo := start
    while !todo.isEmpty do
      let (n, user) := todo.back!
      todo := todo.pop
      if barred.contains n then
        if counts then IO.println s!"{user} uses {n}"; bad := bad + 1
        continue
      if seen.contains n || !(env.getModuleIdxFor? n).any (above.contains env.header.moduleNames[·.toNat]!) then continue
      seen := seen.insert n
      let some d := env.find? n | throw (IO.userError s!"unknown constant {n}")
      todo := todo ++ (d.type.getUsedConstants ++ ((d.value? true).map (·.getUsedConstants)).getD #[]).map (·, n)
  IO.println s!"back: {count} theorems over {seen.size} constants, {barred.size} barred, {bad} faults"
  return if bad == 0 && count > 0 then 0 else 1
