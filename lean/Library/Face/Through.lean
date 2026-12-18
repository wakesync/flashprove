-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Through.lean: parties that read the hash function through a fixed rule. The adversary of every statement keeps the hash function itself.
-/
import Face.CompilerTrees
import Face.Service

set_option autoImplicit false
noncomputable section

namespace VerifiableInference

/-- A rule that answers a query, with queries of its own. -/
abbrev HashRule : Type := BitString → DeterministicOracleAlgorithm Digest

/-- The function that the rule makes of a hash function. -/
def HashRule.on (rule : HashRule) (hash : Hash) : Hash := fun input => (rule input).evaluate hash

variable (rule : HashRule)

/-- The same algorithm, each query answered by the rule. -/
def DeterministicOracleAlgorithm.underRule {α : Type} : DeterministicOracleAlgorithm α → DeterministicOracleAlgorithm α
  | .done result => .done result
  | .query input next => (rule input).bind fun answer => (next answer).underRule

def RandomizedOracleAlgorithm.underRule {α : Type} : RandomizedOracleAlgorithm α → RandomizedOracleAlgorithm α
  | .done result => .done result
  | .query input next => (rule input).asExperimentStep.bind fun answer => (next answer).underRule
  | .sample bound next => .sample bound fun draw => (next draw).underRule

/-- Committer, prover and verifier read through the rule. -/
def ArgumentSystem.underRule (system : ArgumentSystem) : ArgumentSystem :=
  { system with
    sampleCommitmentRandomness := system.sampleCommitmentRandomness.underRule rule
    commit := fun weights randomness => (system.commit weights randomness).underRule rule
    prove := fun weights randomness prompt output => (system.prove weights randomness prompt output).underRule rule
    verify := fun commitment prompt output proof => (system.verify commitment prompt output proof).underRule rule }

/-- Client and bit check read through the rule. -/
def BitCheck.underRule {Announced : Type} (bitCheck : BitCheck Announced) : BitCheck Announced :=
  { bitCheck with
    check := fun commitments prompt output files => (bitCheck.check commitments prompt output files).underRule rule
    read := fun commitments shared evidence => (bitCheck.read commitments shared evidence).underRule rule }

/-- The service reads through the rule. -/
def Service.underRule {I : Interface} (service : Service I) : Service I :=
  { service with
    start := service.start.underRule rule
    batch := fun state mode requests => (service.batch state mode requests).underRule rule
    part := fun state batch ask => (service.part state batch ask).underRule rule }

end VerifiableInference
