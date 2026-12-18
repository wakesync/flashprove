-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.DslTie
open Lean Elab Meta Command Term
namespace Consts
def intExpr : Int → Expr | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n) | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
scoped instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
scoped instance (priority := high) : ToExpr Int := ⟨intExpr, mkConst ``Int⟩
scoped instance (priority := high) {α : Type} [ToExpr α] : ToExpr (Array α) := let usual : ToExpr (Array α) := inferInstance
  { usual with toExpr a := mkAppN (mkConst ``Array.mk [0]) (usual.toExpr a).getAppArgs }
open KL
def decimal (n : Bool) (m : Nat) (e : Int) : Dsl.Decimal := if h : m % 10 ≠ 0 then ⟨n, m, e, .inl h⟩ else { mantissa := 0 }
instance : ToExpr Dsl.Decimal := ⟨fun d => mkApp3 (mkConst ``decimal) (toExpr d.negative) (toExpr d.mantissa) (toExpr d.exponent), mkConst ``Dsl.Decimal⟩
deriving instance ToExpr for Dsl.Atom
deriving instance ToExpr for Dsl.Value
deriving instance ToExpr for Dsl.Scheme
deriving instance ToExpr for Dsl.Model
deriving instance ToExpr for Dsl.Rule
deriving instance ToExpr for Dsl.Constraints
deriving instance ToExpr for Dsl.Spec
deriving instance ToExpr for Var
deriving instance ToExpr for Aff
deriving instance ToExpr for Head
deriving instance ToExpr for KL.Term
deriving instance ToExpr for Spec.Kind
deriving instance ToExpr for Spec.Nm
deriving instance ToExpr for Bridge.Entry
deriving instance ToExpr for Ints.Plane
deriving instance ToExpr for Ints.Curve
deriving instance ToExpr for Ints.Cells
deriving instance ToExpr for Ten.Soft
deriving instance ToExpr for Ten.Coding
deriving instance ToExpr for Ten.Norm
deriving instance ToExpr for Ten.Heads
deriving instance ToExpr for Ten.Value
deriving instance ToExpr for Ten.Group
deriving instance ToExpr for Ten.Steps
deriving instance ToExpr for Ten.Half
deriving instance ToExpr for Ten.Router
deriving instance ToExpr for Ten.Block
deriving instance ToExpr for Ten.Join
deriving instance ToExpr for Ten.Longer
/-- A definition whose value is this closed term. -/
def define (name : Lean.Name) (type value : Expr) (compiled := false) : CoreM Unit := do
  addDecl <| .defnDecl { name, levelParams := [], type, value := ShareCommon.shareCommon' value, hints := .regular 1, safety := .safe }
  if compiled then compileDecls #[name] else modifyEnv (addNoncomputable · name)
def quoted {α : Type} [ToExpr α] (name : Lean.Name) (x : α) (compiled := false) : CoreM Unit := define name (toTypeExpr α) (toExpr x) compiled
def listOf (type : Expr) (xs : List Expr) : Expr := xs.foldr (mkApp3 (mkConst ``List.cons [0]) type) (mkApp (mkConst ``List.nil [0]) type)
/-- The kernel evaluates: a = b by rfl, or a decidable proposition. Free variables stay. -/
elab "kern" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let pf ← match t.eq? with
    | some (α, a, _) => pure (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)
    | none => do let d ← mkDecide t; pure (mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! reflBoolTrue)
  let e ← withOptions (Elab.async.set · false) (mkAuxTheorem t pf (zetaDelta := true) (cache := false))
  g.assign e
end Consts
