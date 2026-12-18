-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployRead
import Proofs.Extra.JudgeServes
import Proofs.Joint.Keys

/-! A judged request is valid in the judge's IOP. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Deploy
open Statements
variable {z : Whole} {r : Reading z}

theorem judged_valid (j p w g u) (v : (z.judge j).onTensors.IsJudged (Judged.weightsOf (r.J j) w) (Judged.safeguardOf (r.J j) g) u) (f : (r.J j).iop.WellFormed (0 :: u.prompt) u.output) :
    (r.J j).iop.Allows p (u.score :: u.prompt) ∧ (r.J j).iop.ValidOutput w (u.score :: u.prompt) u.output ∧ u.bits = (r.J j).iop.bits p w g (u.score :: u.prompt) u.output ∧ u.score < 42 :=
  have k := (r.judged j).valid p w g u v f
  ⟨k.1, k.2.1, k.2.2, k.2.1.1.1.1⟩

theorem bound_unmapped {α β : Type} (f : α → β) : ∀ (a : RandomizedAlgorithm α) n, (a >>= fun x => pure (f x)).QueryBound n → a.QueryBound n
  | .done _, _, _ => Keys.bound_pure ..
  | .query _ _, 0, u => u.elim
  | .query _ k, n + 1, u => fun x => bound_unmapped f (k x) n (u x)
  | .sample _ k, n, u => Keys.bound_sample.2 fun x => bound_unmapped f (k x) n (Keys.bound_sample.1 u x)

end Proofs.Extra.Deploy
