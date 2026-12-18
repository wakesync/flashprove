-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Extras
import Proofs.Single.Partial

open scoped Proofs.Conditions Classical
open Statements Proofs Proofs.Single Proofs.Argument

theorem Proofs.Single.iopFor_univ (files : ParsedVerifierDescription) {E E' ε} (sound : SoundOnRequests (files.iopFor Finset.univ) E E' ε) : SoundOnRequests files.iop E E' ε := by
  have e : (files.iopFor Finset.univ).bothChecks = files.iop.bothChecks := by
    have : (files.iopFor Finset.univ).onlineBatch = files.iop.onlineBatch := funext fun _ => if_pos (Finset.mem_univ _)
    exact congrArg (β := _ → _ → _ → files.iop.Proof → _) (fun b => HolographicProtocol.bothChecks { files.iop with onlineBatch := b }) this
  intro n n' k State C prover a b
  have := sound n n' k State C prover a b
  rw [e] at this
  refine le_trans (MeasureTheory.lintegral_mono fun _ => MeasureTheory.measure_mono ?_) this
  exact fun _ ⟨r, π, b, l, m, s, x, i, no⟩ => ⟨r, π, b, l, m, s, x, i, fun ⟨w, u, g, v, y⟩ => no ⟨w, u, g, v, y.1.1, y.2⟩⟩

