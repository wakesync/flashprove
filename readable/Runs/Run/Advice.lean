-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kernel runs the gauge of advice. -/
import Run.Floats
import Run.Chain
import Run.AdviceCopies
namespace Readable.Kernel.Advice
open Lean Meta Elab Term Command Advised
deriving instance Inhabited for Tensor.V, Seating.V
def raw {α} [ToExpr α] (x : α) : Expr := (toExpr x).replace fun e => e.nat?.map mkRawNatLit
/-- The term of a table. -/
unsafe def tabled (type : Expr) (x : NonScalar) : MetaM (Option Expr) := do
  if type.isConstOf ``ArrV then
    let a : ArrV := unsafeCast x
    return mkApp2 (mkConst ``ArrV.mk) (raw a.shape) (mkApp (mkConst ``Advised.values) (raw ((Advised.table a.entry).rdropWhile (· == top))))
  let .forallE _ a b _ ← whnfR type | return none
  if a.isAppOf ``List ∧ b.isAppOf ``V then
    let f : List TermV → V (List TermV) := unsafeCast x; let u : Atom.V := default
    return if f [⟨1, [({ u with parts := [⟨1, [(u, []), (u, [])]⟩] }, [])]⟩] (ahead 0) matches .ok .. then a else none
  discard (synthInstance (mkApp2 (mkConst ``Frozen) type (← mkFreshExprMVar (mkSort 1))))
  let by' {β δ} [Frozen β δ] [ToExpr δ] (c : Name) := some (mkApp (mkConst c) (raw (Frozen.take (unsafeCast x : β))))
  if a.isConstOf ``Unit then
    return (.lam `x a · .default) <$> (← if b.isForall then tabled b ((unsafeCast x : Unit → NonScalar) ()) else pure (mkRawNatLit ((unsafeCast x : Unit → ℕ) ())))
  if b.isConstOf ``Unit then return some (.lam `x a (mkConst ``Unit.unit) .default)
  if a.isConstOf ``WordBlock then return by' (β := BlockV) ``Advised.onBlock
  if a.isAppOf ``List then return by' (β := Advised.Values) ``Advised.values
  if a.isConstOf ``Nat then return if b.isForall then by' (β := ℕ → List ℕ → V ℕ) ``Advised.onPoint else by' (β := ℕ → V (Unit → Unit → Unit → ℕ)) ``Advised.onPlaces
  if b.isForall ∧ !b.bindingDomain!.isAppOf ``List then return by' (β := Advised.Values → Advised.Values → ℕ) ``Advised.onBoth
  return if b.isConstOf ``Nat then by' (β := (Unit → ℕ) → ℕ) ``Advised.onZero else by' (β := Advised.Values → Advised.Values) ``Advised.onZeros
def Clear (v : Setting → Text.V) (s : Setting) (choices : Choices) : Prop := ∀ _ : Bool, Runs (v s).run { choices, work := s.parameters.work } fun _ => True
elab "#cut_advice " n:ident x:term:max : command => liftTermElabM <| patient do
  let x ← instantiateMVars (← elabTermAndSynthesize x none)
  let text ← whnfR (mkApp (mkConst ``Texts.batch) (← whnf (mkApp (mkConst ``Inputs.texts) x)).appArg!)
  let c := text.getAppFn.constName!; let env ← getEnv; let twins (l : List Name) := (l.map (here · ++ `V)).filter env.contains
  let v := Expr.lam `s (mkConst ``Setting) (mkAppN (mkConst (here (if c == ``Bfloat.batchText then ``Bfloat.plainText else c) ++ `V)) (#[Expr.bvar 0] ++ text.getAppArgs.extract 0 3)) .default
  let s := mkApp (mkConst ``Setting.mk) (← withTransparency .all (Meta.reduce (mkApp (mkConst ``Text.parameters) text)))
  let choices ← whnfR (mkApp2 (mkConst ``Inputs.choices) x (toExpr "proof"))
  let p : Walk.Plan := if c == ``Chain.batchText then chainPlan else
    { cut := cuts ++ floatCuts, smaller := stageCuts, opens := ``Bfloat.plainLayer :: ``Bfloat.seatings :: ``Mixed.layer :: ``Bfloat.seating :: opens, ways := ``Mixed.scanWays }
  unsafe Walk.cutClaim n.getId (mkApp3 (mkConst ``Clear) v s choices) [(`model, text.getArg! 0), (`choices, choices), (`setting, s)]
    { cut := twins p.cut, smaller := twins p.smaller, smallest := twins p.smallest, opens := ``LiftSem.lift :: twins p.opens, ways := here p.ways ++ `V
      quoted := tabled, quoting := ``tabled, waits := true, fixed := true, steering := ``V :: twins [``Seating, ``Model.Marked, ``Chain.Seen]
      shared := twins [``Atom, ``Grid, ``Table, ``Ruled, ``Queries, ``Tensor, ``QueryTerm, ``SheetState, ``Bfloat.Site, ``Bfloat.Plan, ``Chain.Region, ``Chain.Trees, ``BinaryRoot] }
def Sets (s : Setting) (x : Text) : Prop := x.parameters = s.parameters ∧ s.parameters.advice = true ∧ s.parameters.direct = false ∧ s.parameters.share = 0
/-- **A text with advice expands**, if it runs and its gauge runs. -/
theorem Clear.expands {v s x c p} (h : Clear v s c) (is : ∀ s ω, @den s _ _ _ ω x (v s)) (g : Gives x c p) (same : Sets s x) : (x.expand c).isOk := by
  obtain ⟨_, ⟨⟩, _⟩ | ⟨y, ran, -⟩ := h true
  obtain ⟨P, t, a, -⟩ := g.ran
  have := clean (e := y.2) (fun ω => Text.run.den (is _ ω)) same.2 (by simp only [Stacked.on] at ran; split at ran <;> cases ran; assumption) (same.1 ▸ a)
  simp only [Text.expand, EStateM.run, a, this]; rfl
variable {s : Setting} {w f : ℕ} {c : Choices} {p : Program}
theorem Clear.plain {M} (h : Clear (@Advised.Bfloat.plainText.V · M w f) s c) : let x := @Bfloat.plainText M w f; Gives x c p → Sets s x → (x.expand c).isOk := h.expands fun _ _ => by twinA
theorem Clear.mixed {M} (h : Clear (@Advised.Mixed.batchText.V · M w f) s c) : let x := @Mixed.batchText M w f; Gives x c p → Sets s x → (x.expand c).isOk := h.expands fun _ _ => by twinA
theorem Clear.far {M} (h : Clear (@Advised.Chain.batchText.V · M w f) s c) : let x := @Chain.batchText M w f; Gives x c p → Sets s x → (x.expand c).isOk := h.expands fun _ _ => by twinA
end Readable.Kernel.Advice
