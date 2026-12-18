-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Twins of definitions that are over a type of results. -/
import Direct.Twin
open Lean Meta Elab Command Term
namespace Readable.Direct
/-- As twin, for f of instances, one argument and then a type α. In f.V its meaning takes the place of α. -/
elab "twin_over " f:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo f; let info ← getConstInfoDefn n; let k := shared (← getEnv) info.value
  withScope fun c => lambdaBoundedTelescope (bare info.value) (k + 2) fun all body => do
  let x := all[k]!; let α := all[k + 1]!; let xs := #[c.setting] ++ all[:k]
  withLocalDecl `β .implicit (mkSort 1) fun β => withLocalDecl `sem .instImplicit (mkApp3 (mkConst ``Sem) c.setting α β) fun i => do
  let same ← c.same (← inferType x)
  withLocalDeclD `y (← c.sem (← inferType x)).get!.1 fun y => do withLocalDeclD `h (← c.claim x y) fun h => do
    let y := if same then x else y
    let (v, p) ← (if same then c else { c with known := [(x.fvarId!, y, h)] }).twin body; let ys := xs ++ #[y, β]
    let some (t, _) ← c.sem (← inferType body) | unreachable!
    let value ← instantiateMVars (← mkLambdaFVars ys v)
    addDecl (.defnDecl (mkDefinitionValEx (n ++ `V) [] (← mkForallFVars ys t) value (.regular (getMaxHeight (← getEnv) value + 1)) .safe [n ++ `V]))
    modifyEnv (addNoncomputable · (n ++ `V))
    let zs := xs ++ #[α, β, i, c.ω, x] ++ if same then #[] else #[y, h]
    let claim ← c.claim (mkAppN (mkConst n) all) (mkAppN (mkConst (n ++ `V)) ys)
    addDecl (.thmDecl ⟨⟨n ++ `den, [], ← instantiateMVars (← mkForallFVars zs claim)⟩, ← instantiateMVars (← mkLambdaFVars zs p), [n ++ `den]⟩)
    denRules.add (n, n ++ `den)
end Readable.Direct
