-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What runs of the functions in bf16 need further. -/
import Run.Texts
import Run.FloatCopies
namespace Readable.Kernel
open Lean Meta Elab Term Command
def floatCuts := [``Bfloat.layer, ``Bfloat.Plan.run, ``Bfloat.norm, ``Bfloat.attention, ``Bfloat.gated, ``Bfloat.judge, ``Bfloat.answers, ``Bfloat.wellPlanned, ``Mixed.scan,
  ``Mixed.experts, ``advisedRiders, ``Format.farWords, ``Format.vocabulary, ``Format.normWords, ``Format.lastWords, ``Format.onMenu, ``Format.routers, ``Format.groups, ``Format.narrow]
def formatCuts := [``Format.state, ``Format.rule, ``Format.notNegative, ``Format.between, ``Format.leading, ``Format.hears, ``Format.vocabulary,
  ``Format.furtherWords, ``Format.normWords, ``Format.lastWords, ``Format.groups]
def stageCuts := [``followLine, ``lowerTrees, ``endStage, ``beginAdvised, ``drawPrime, ``LateSum.close, ``Stage.rootC, ``Stage.fold, ``Stage.query, ``Housed.rootC,
  ``Housed.fold, ``Housed.query, ``Bfloat.Plan.completed, ``Bfloat.takeCopies, ``closeRows, ``Bfloat.norm, ``Bfloat.attention, ``Bfloat.gated, ``Mixed.scan, ``Mixed.experts]
/-- The same as #cut. -/
elab "#cut_floats " n:ident x:term:max program:str : command => liftTermElabM <| patient do
  let x ← instantiateMVars (← elabTermAndSynthesize x none); let p := toExpr program.getString
  let T := (← whnf (mkApp (mkConst ``Inputs.texts) x)).appArg!
  let open' (e : Expr) := Meta.transform e (post := fun e => return .done (← if e.getAppFn.constName?.any (·.getPrefix == ``Texts) then whnfR e else pure e))
  let text ← open' (← whnfCore (← unfoldDefinition (mkApp2 (mkConst ``textOf) T p)))
  let some model := (text.find? (·.isAppOf ``Mixed.mk) <|> text.find? (·.isAppOf ``Bfloat.mk)) | throwError "no model"
  let choices ← whnfR (mkApp2 (mkConst ``Inputs.choices) x p)
  unsafe Walk.cutClaim n.getId (mkApp3 (mkConst ``Gives) text choices (← Walk.someProgram)) [(`model, model), (`choices, choices)]
    { cut := cuts ++ if program.getString = "ranges" ∧ model.isAppOf ``Mixed.mk then formatCuts else floatCuts, smaller := if program.getString = "proof" then stageCuts else ``batchInSets :: finer, opens := ``Bfloat.plainLayer :: ``Bfloat.seatings :: ``Mixed.layer :: ``Bfloat.seating :: opens
      once := [``Format.byOracle, ``Format.vacancies], ways := ``Mixed.scanWays, waits := program.getString = "proof" }
end Readable.Kernel
