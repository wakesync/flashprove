-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.SampleSpecs
import KL.EvalFitsMember
import KL.EvalResolve

/-! The program's tests on the sample specs, run by the kernel. -/

open Statements KL KL.Dsl KL.Eval
namespace Proofs.Further
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem fits_llama : (fits Sample.maverick Sample.llamaLike).toBool := by decide +kernel
theorem fits_mixed : (fits Sample.maverick Sample.mixed).toBool := by decide +kernel
theorem tight_llama : Tight Sample.maverick Sample.llamaLike := by decide +kernel
theorem tight_mixed : Tight Sample.maverick Sample.mixed := by decide +kernel
theorem resolved : ∀ s ∈ [Sample.maverick, Sample.llamaLike, Sample.mixed], s.resolved [] = s ∧ (s.filled []).turnsFound := by decide +kernel
end Proofs.Further
