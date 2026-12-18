-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kernel runs the gauge. -/
import Run.Classes
import Run.GaugeFacts
namespace Readable.Kernel
open Lean Meta Elab Term Command Gauge
def raw {α} [ToExpr α] (x : α) : Expr := (toExpr x).replace fun e => e.nat?.map mkRawNatLit
/-- The term of a table. -/
unsafe def tabled (type : Expr) (x : NonScalar) : MetaM (Option Expr) := do
  if type.isConstOf ``ArrV then
    let a : ArrV := unsafeCast x
    return mkApp2 (mkConst ``ArrV.mk) (raw a.shape) (mkApp (mkConst ``Gauge.values) (raw ((Gauge.table a.entry).rdropWhile (· == top))))
  let .forallE _ a b _ ← whnfR type | return none
  discard (synthInstance (mkApp2 (mkConst ``Frozen) type (← mkFreshExprMVar (mkSort 1))))
  let by' {β δ} [Frozen β δ] [ToExpr δ] (c : Name) := some (mkApp (mkConst c) (raw (Frozen.take (unsafeCast x : β))))
  if a.isConstOf ``Unit then
    return (.lam `x a · .default) <$> (← if b.isForall then tabled b ((unsafeCast x : Unit → NonScalar) ()) else pure (mkRawNatLit ((unsafeCast x : Unit → ℕ) ())))
  if b.isConstOf ``Unit then return some (.lam `x a (mkConst ``Unit.unit) .default)
  if a.isAppOf ``List then return by' (β := Gauge.Values) ``Gauge.values
  if a.isConstOf ``Nat then return if b.isForall then by' (β := ℕ → List ℕ → V ℕ) ``Gauge.onPoint else by' (β := ℕ → V (Unit → Unit → Unit → ℕ)) ``Gauge.onPlaces
  return if b.isConstOf ``Nat then by' (β := (Unit → ℕ) → ℕ) ``Gauge.onZero else by' (β := Gauge.Values → Gauge.Values) ``Gauge.onZeros
def directed (p : Parameters) (direct : Bool) : Parameters := { p with direct }
run_meta copies [``directed]
/-- With or without its circuit, the gauge runs. -/
def Clear (v : Setting → Gauge.Text.V) (x : Text) (choices : Choices) : Prop := ∀ d, Runs (v ⟨directed x.parameters d⟩).run { choices } fun _ => True
unsafe def gauged (env : Environment) : Walk.Plan := let twins (l : List Name) := (l.map (here · ++ `V)).filter env.contains
  { cut := ``KL.Menu.maskKey :: ``forRun :: twins (``delegate :: classes.cut), opens := twins (classes.opens.erase ``polynomialIn) ++ [``LiftSem.lift, ``Menu.Class.batch, ``commits]
    quoted := tabled, quoting := ``tabled, waits := true, fixed := true, smaller := ``forRun :: twins classes.smaller
    facts := [``Gauged.OnWords, ``Gauged.OnTensors, ``Gauged.OnTrees, ``Gauged.OnPieces]
    steering := ``V :: twins (``Seating :: classes.steering), shared := twins [``Atom, ``Grid, ``Table, ``Ruled, ``Model.Planned, ``Queries, ``Tensor]
    splitAt := twins [``delegate], once := classes.once ++ twins [``Format.sets, ``Format.reading, ``Format.oracles], shown := classes.shown }
elab "#cut_gauge " n:ident K:term:max x:term:max choices:term:max : command => liftTermElabM <| patient do
  let [K, x, choices] ← [K, x, choices].mapM fun t => do whnfR (← instantiateMVars (← elabTermAndSynthesize t none)) | failure
  let v := Expr.lam `s (mkConst ``Setting) (mkAppN (mkConst (here (if x.isAppOf ``commits then ``Menu.Class.commitProof else ``Menu.Class.batch) ++ `V)) (#[.bvar 0] ++ x.getAppArgs)) .default
  unsafe Walk.cutClaim n.getId (mkApp3 (mkConst ``Clear) v x choices) [(`model, K), (`choices, choices)] { gauged (← getEnv) with waits := !x.isAppOf ``commits }
theorem Clear.passes {v x c} (h : Clear v x c) (is : ∀ s ω, @den s _ _ _ ω x (v s)) (plain : x.parameters.advice = false ∧ x.parameters.share ≠ 0) :
    Spared tests x c := by
  suffices ∀ d e, Text.expand ⟨directed x.parameters d, x.run⟩ c = .error e → e ∉ tests from ⟨this _, this _⟩
  intro d e stop; obtain ⟨_, ⟨⟩, _⟩ | ⟨y, ran, -⟩ := h d
  let _ : Setting := ⟨directed x.parameters d⟩
  refine Gauge.passes (e := y.2) (fun ω => Gauge.Text.run.den (is _ ω)) plain ?_ stop
  simp only [Stacked.on] at ran; split at ran <;> cases ran; assumption
variable {K : Menu.Class} {Y : Menu.Shapes} {file : ℕ} {c : Choices}
theorem share_ne : K.share ≠ 0 := by unfold Menu.Class.share; split <;> decide
theorem batch_clear {work} (h : Clear (@Gauge.Menu.Class.batch.V · K Y work file) (K.batch Y work file) c) :
    Spared tests (K.batch Y work file) c := h.passes (fun _ _ => by twinG) ⟨rfl, share_ne⟩
theorem commit_clear {lines} (h : Clear (@Gauge.Menu.Class.commitProof.V · K Y lines file) (commits K Y lines file) c) :
    Spared tests (commits K Y lines file) c := by
  unfold Spared; rw [(commits_eq ..).1.1, (commits_eq ..).1.2]; exact Clear.passes (x := K.commitProof Y lines file) h (fun _ _ => by twinG) ⟨rfl, share_ne⟩
end Readable.Kernel
