-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where the programs are cut. -/
import Run.Walk
namespace Readable.Kernel
def cuts := [``Model.Planned.run, ``Model.layer, ``Model.judge, ``Model.report, ``Model.inOrder, ``closeLarge, ``ridersAlone, ``closeQueries, ``closeIndex, ``delegate,
  ``openKept, ``bringToRows, ``Tie.finish, ``batchInSets, ``Format.ranged, ``finishBatch]
def finer := [``followLine, ``lowerTrees, ``endStage, ``Model.Long.joinedPiece, ``Model.layer, ``Model.average]
def opens := [``Model.markRows, ``Model.Long.shared, ``Model.attention, ``Model.Long.spread, ``stateFormat]
open Lean Meta Elab Term Command
def textOf (T : Texts) : String → Text
  | "proof" => T.batch | "ranges" => T.modelProof | "guard" => T.guardProof | "link" => linkText T.modelFrame | "guard-link" => linkText T.guardFrame
  | "twin" => twinText T.modelFrame (2 ^ 32) | _ => linkText { T.modelFrame with n := 2 ^ 32 }
def patient {α} (x : TermElabM α) : TermElabM α := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <|
  withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o 0) 1000000) false) x
/-- Cuts up the run of one program. The facts are equations, which other files prove. -/
elab "#cut " n:ident x:term:max program:str facts:ident* : command => liftTermElabM <| patient do
  let x ← instantiateMVars (← elabTermAndSynthesize x none); let p := toExpr program.getString
  let x ← whnfD x; let T := (← whnf (mkApp (mkConst ``Inputs.texts) x)).appArg!
  let open' (e : Expr) := Meta.transform e (post := fun e => return .done (← if e.isProj ∨ e.getAppFn.constName?.any (·.getPrefix ∈ [``Texts, ``Inputs, ``Subtype]) then whnfCore ((← unfoldDefinition? e).getD e) else pure e))
  let text ← open' (← whnfCore (← unfoldDefinition (mkApp2 (mkConst ``textOf) T p)))
  unsafe Walk.cutUp n.getId text (← whnfR (mkApp2 (mkConst ``Inputs.choices) x p)) cuts finer opens (← facts.toList.mapM (realizeGlobalConstNoOverload ·))
/-- The kernel proves every n-th check from number i on. -/
elab "#prove " x:ident i:num " / " n:num facts:ident* : command => liftTermElabM <| patient do
  unsafe Walk.prove x.getId (· % n.getNat = i.getNat) (← facts.toList.mapM (realizeGlobalConstNoOverload ·))
elab "#conclude " x:ident facts:ident* : command => liftTermElabM <| patient do Walk.conclude x.getId (← facts.toList.mapM (realizeGlobalConstNoOverload ·))
end Readable.Kernel
