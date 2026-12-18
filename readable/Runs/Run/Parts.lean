-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A long check is cut in one file, proved in several and closed in one. -/
import Run.Texts
namespace Readable.Kernel.Walk
open Lean Meta Elab Term Command
def waiting (name : Name) (i : Nat) : MetaM (Option DefinitionVal) := do
  let some (.defnInfo d) := (← getEnv).find? (name ++ .mkSimple s!"Check{i}") | return none
  return if d.value.isForall ∨ d.value.isAppOf ``Runs then d else none
unsafe def refine (name : Name) (d : DefinitionVal) : MetaM Unit := do
  let plan ← getConstInfoDefn (name ++ `plan); let above := above (← getEnv)
  let ([told, steering, shared, once, shown, cut, smallest, [ways, quoting], inputs], fixed) ← evalExpr (List (List Name) × Bool) plan.type plan.value | failure
  let inputs := (← inputs.mapM fun n => return (Lean.mkConst n, ← evalConst NonScalar n)) ++ [(Lean.mkConst (name ++ `quick.direct), unsafeCast false)]
  let quoted ← if quoting.isAnonymous then pure fun _ _ => pure none else evalConst _ quoting
  let start : Walker := { top := name, name := d.name, facts := told, steering, shared, once, shown, cut, opens := above cut [], ways, fixed, inputs, quoted, fine := true
                          finer := [(smallest, above smallest [])], back := [([], [])] }
  forallTelescope d.value fun xs goal => StateRefT'.run' (s := start) do
    StateRefT'.run' (s := {}) do
      discard (unquote goal.appArg!.bindingBody!.appArg!)
      for h in xs do if let some (type, .app (.app _ c) y, value) := (← inferType h).eq? then
        let y : Known := ⟨y, type, value, h, c, ← synthInstance (mkApp2 (Lean.mkConst ``Control.Right) type c), ← unquote value⟩
        modifyThe Walker fun s => { s with known := s.known.push y }
    discard (aside (d.name ++ `runs) (Lean.mkConst d.name) (← mkLambdaFVars xs (← walk goal)))
elab "#refine " x:ident i:num : command => liftTermElabM <| patient do (← waiting x.getId i.getNat).forM (unsafe refine x.getId ·)
/-- As #prove, after #refine and the proofs of the pieces. -/
elab "#close " x:ident i:num " / " n:num facts:ident* : command => liftTermElabM <| patient do
  let facts ← facts.toList.mapM (realizeGlobalConstNoOverload ·); let i := i.getNat; let long ← waiting x.getId i
  for d in long do
    conclude d.name facts
    addDecl (.thmDecl { name := x.getId ++ .mkSimple s!"check{i}", levelParams := [], type := Lean.mkConst d.name, value := Lean.mkConst (d.name ++ `gives) })
  unsafe prove x.getId (fun j => j % n.getNat = i ∧ (j ≠ i ∨ long.isNone)) facts
end Readable.Kernel.Walk
