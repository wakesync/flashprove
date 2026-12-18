-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.Count
import Proofs.Own.Extend
import Proofs.Serves.Main
import Proofs.Steps.CompleteRuns
import Proofs.Steps.SoundSteps

open scoped Proofs.Conditions

/-! Provers that act alike at the secrets pass alike. -/

noncomputable section
namespace Proofs.Steps
open Statements Proofs.Serves Proofs.Own

theorem pass_of_same {P : HolographicProtocol} {H : HonestProvers P} {c o s Good} (ec : (swap H c o).committers s = H.committers s) (eo : (o · s) = (H.onlineProver · s))
    (pass : BatchesPass (swap H c o) s Good) : BatchesPass H s Good := by
  have eo p := congrFun eo p
  have ec₁ : c.1 s.1 = H.modelCommitter s.1 := funext₂ fun ρ ρ' => congrArg (·.1) (congrFun₂ ec ρ ρ')
  have ec₂ : c.2 s = H.safeguardCommitter s := funext₂ fun ρ ρ' => congrArg (·.2) (congrFun₂ ec ρ ρ')
  simpa only [BatchesPass, Honours, HonestProvers.commitOutputs, HonestProvers.committers, ec₁, ec₂, eo] using pass

end Proofs.Steps
