-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where batches of long requests in bf16 are cut. -/
import Run.Texts
import Run.ChainCopies
namespace Readable.Kernel
open Lean Meta Elab Term Command Readable.Chain
def chainPlan : Walk.Plan where
  cut := cuts ++ [``Step.run, ``Bfloat.norm, ``Chain.attention, ``Bfloat.layer, ``Chain.judge, ``Bfloat.answers, ``Chain.step, ``Bfloat.wellPlanned, ``advisedRiders,
    ``primeStage, ``tiling, ``starting, ``playRound, ``openTrees, ``sumTables, ``hashEnds, ``link, ``ending, ``switch, ``joinFew, ``descend, ``endStages, ``Sums.join]
  opens := [``Chain.seating, ``seen, ``Model.markRows]
  smaller := [``Bfloat.Plan.completed, ``lateClaim, ``LateSum.close, ``endAdvised, ``descend, ``Sums.powerRule]
  smallest := [``followLine, ``lowerTrees, ``drawPrime, ``Stage.rootC, ``Stage.fold, ``Stage.query, ``descendTree]
  waits := true
  ways := ``farWays
/-- The same as #cut. -/
elab "#cut_chain " n:ident x:term:max facts:ident* : command => liftTermElabM <| patient do
  let x ← instantiateMVars (← elabTermAndSynthesize x none)
  let text ← whnfR (mkApp (mkConst ``Texts.batch) (← whnf (mkApp (mkConst ``Inputs.texts) x)).appArg!)
  let some model := text.find? (·.isAppOf ``Far.mk) | throwError "no model"
  let choices ← whnfR (mkApp2 (mkConst ``Inputs.choices) x (toExpr "proof"))
  unsafe Walk.cutClaim n.getId (mkApp3 (mkConst ``Gives) text choices (← Walk.someProgram)) [(`model, model), (`choices, choices)]
    { chainPlan with facts := ← facts.toList.mapM (realizeGlobalConstNoOverload ·) }
end Readable.Kernel
