-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Single.Library
noncomputable section
open scoped ENNReal Classical
open Statements
open CommitAndProve (OracleAlgorithm AdvVerifier realLoop idealLoop)
open Proofs.Single in
theorem Proved.commitAndProveAsInImplementation : delta% Statements.Goal.commitAndProveAsInImplementation := by
  intro R Key Proof A E S α ε ζ
  refine ⟨⟨fun h => ⟨(complete_iff ..).1 h.1, (binding_iff ..).1 h.2.1, (private_iff ..).1 h.2.2⟩,
    fun h => ⟨(complete_iff ..).2 h.1, (binding_iff ..).2 h.2, (private_iff ..).2 h.3⟩⟩,
    fun h => ⟨(complete_iff ..).1 h.1, ⟨_, (binding_iff ..).1 h.2.1⟩, _, fun i Z valid => (private_iff ..).1 h.2.2 i _ fun v x u e => ?_⟩⟩
  have := valid v.sessions
  rwa [show Z i v.sessions = (x, u) from Option.some.inj e] at this

