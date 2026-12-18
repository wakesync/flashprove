-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same for the gauge. -/
import Run.Commit
import Run.Gauges
namespace Readable.Kernel.Gauged
open Lean Meta Elab Term Command Gauge
run_meta again (opening.map (here · ++ `V)) [``lowerTrees.V, ``takeTerms.V]
unseal parted in
theorem alive : @moveAlive.V.again = @moveAlive.V := by unfold moveAlive.V.again sumcheck.V.again; simp only [mapRuns_eq]; rfl
noncomputable def lowering [Setting] (trees : List Products.V) (l : List ℕ) : StateT Oracles.V V (List Products.V) := nowAll (nowBoth now now) l.zipIdx fun places => do
  let left := (← move.V.again (l.map (Products.summand.V trees[·]! Setting.parameters.cards)) none false 1).left
  trees.zipIdx.mapM fun x => (placeIn places x.2).elim (pure x.1) fun j => StateT.lift (Products.lowered.V x.1 left[j]!)
noncomputable def taking [Setting] (places : List ℕ) : All (List TermV) := StateT.modifyGet fun s => (places.map (s.waiting[·]!), { s with waiting := removing s.waiting places })
run_meta copies [``lowering, ``taking]
noncomputable def _root_.Readable.Gauge.takeTerms.V.again.quick := @taking.quick
theorem _root_.Readable.Gauge.takeTerms.V.again.quick_eq : @takeTerms.V.again = @takeTerms.V.again.quick := .trans (by funext; simp only [taking, removing_eq]; rfl) taking.quick_eq
noncomputable def _root_.Readable.Gauge.lowerTrees.V.again.quick := @lowering.quick
theorem _root_.Readable.Gauge.lowerTrees.V.again.quick_eq : @lowerTrees.V.again = @lowerTrees.V.again.quick := .trans (by
  funext; unfold lowering move.V.again; simp only [now_eq, nowAll_eq, nowBoth_eq, placed, alive]; rfl) lowering.quick_eq
def Opened : Prop := @flush.V = @flush.V.again
def Proved : Prop := @prove.V = @prove.V.again
def Lowered : Prop := @descendTrees.V = @descendTrees.V.again
def Closed : Prop := @List.forM All _ Words = inShort
def Claimed : Prop := @List.forM All _ (Products.V × Products.V × (Products.V → All Unit)) = inShort
theorem reopened : Opened := by unfold Opened flush.V.again reducePlain.V.again reduce.V.again; rw [alive]; rfl
theorem advised : @commitWords.V = @commitWords.V.again := by unfold commitWords.V.again; simp only [mapRuns_eq]; rfl
theorem followed : @follow.V = @follow.V.again := by funext _ a _ b c; have := fun k => alongScript_eq (f := followLine.V.again a b c k) fun _ _ => rfl; unfold follow.V.again; simp only [this]; rfl
theorem proved : Proved := by
  unfold Proved prove.V.again openKept.V.again bringToRows.V.again descend.V.again followChosen.V.again; rw [← advised, ← followed, ← reopened]; rfl
theorem lowered : Lowered := rfl
theorem closed : Closed := inShort_eq
theorem claimed : Claimed := inShort_eq
elab "#cut_gauged " n:ident K:term:max x:term:max choices:term:max : command => liftTermElabM <| patient do
  let [K, x, choices] ← [K, x, choices].mapM fun t => do whnfR (← instantiateMVars (← elabTermAndSynthesize t none)) | failure
  let v := Expr.lam `s (mkConst ``Setting) (mkAppN (mkConst ``Gauge.Menu.Class.commitProof.V) (#[.bvar 0] ++ x.getAppArgs)) .default
  unsafe Walk.cutClaim n.getId (mkApp3 (mkConst ``Clear) v x choices) [(`model, K), (`choices, choices)] (finely (gauged (← getEnv)) `Readable.Kernel.Gauged (here · ++ `V))
end Readable.Kernel.Gauged
