-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lean
open Lean Meta
/-- The right side of f's equation, as a function of g and of f's arguments. -/
elab "unfolded% " f:ident g:ident : term => do
  let g := mkConst (← realizeGlobalConstNoOverload g)
  let some e ← getUnfoldEqnFor? (← realizeGlobalConstNoOverload f) true | throwError "no equation"
  withLocalDeclD `g (← inferType g) fun x => do forallTelescope (← inferType (mkConst e)) fun xs b => mkLambdaFVars (#[x] ++ xs) (b.appArg!.replace fun y => if y == g then x else none)
/-- The value of f, with the methods of instances unfolded. -/
elab "methods% " f:ident : term => do
  Meta.transform (← getConstInfoDefn (← realizeGlobalConstNoOverload f)).value (pre := fun e => do
    if e.isAppOf ``OfNat.ofNat ∨ e.isAppOf ``HSub.hSub then return .done e
    return ((← withTransparency .instances (unfoldProjInst? e)).map (.visit ·.headBeta)).getD .continue)
