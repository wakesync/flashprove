-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployTop
import Proofs.Goals.ExtraDeploymentsLater

/-! Deployments may show requests later. -/

open Statements Proofs.Extra.Deploy Proofs.Extra.Lift.Deployed in
theorem Proved.systemsDiscloseLater : delta% Statements.Goal.systemsDiscloseLater := by
  refine (wrapped_hide shows_wraps Proofs.Extra.Deploy.read).imp fun S => .imp_right fun k ι z H s F a N J t b => ?_
  intro Hides
  have all ε (k : ∀ calls, StatefulProver.ZeroKnowledge (fun a => (z a).translated.index) (fun a => ((z a).translated.prover (H a) (s a) (F a)).disclosingLater readTurn splitAnswer t) (S <| z ·) calls
      fun n _ => if n ≤ 2 ^ 64 then ε else 1) : Hides ε := fun calls =>
    Eq.mp (congrArg (StatefulProver.ZeroKnowledge _ · _ _ _) (funext fun a => congrArg (StatefulProver.disclosingLater _ · _ _) (funext fun y => by cases y <;> rfl))) (k calls)
  exact (k ι z H s F a N J t b).imp (fun k => all _ (k · fun _ _ => trivial)) fun k c => all _ (k c · fun _ _ => trivial)
