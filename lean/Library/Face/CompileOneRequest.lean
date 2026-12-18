-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompileOneRequest.lean: the compiled prover of one request at other draws and names, and what it means that a system is near another sampler and prover.
-/
import Face.CompileHides

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference

/-- With another sampler and prover the real experiment of zero knowledge moves by at most the distance, for all weights, choosers of requests and
verifiers, within so many queries and proofs. -/
def ArgumentSystem.ProvesNear (system : ArgumentSystem) (sample : RandomizedOracleAlgorithm system.CommitmentRandomness)
    (prove : system.Weights → system.CommitmentRandomness → List Token → List Token → RandomizedOracleAlgorithm system.Proof)
    (queries proofs : ℕ) (distance : ℝ≥0∞) : Prop :=
  ∀ weights chooser verifier, (∀ commitment, (verifier commitment).QueryBound queries) → ∀ count ≤ proofs,
    statisticalDistance (Prob (realExperiment system verifier chooser weights count))
      (Prob (realExperiment { system with sampleCommitmentRandomness := sample, prove } verifier chooser weights count)) ≤ distance

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (claims : ServiceClaims T) (other : OtherFiles family Tape) (provider : T.Provider) (mode : T.Mode)

/-- The field prove of compile, with the draw of the tape and the names as arguments. -/
def Provers.proveOne (tape : RandomizedOracleAlgorithm (Tape mode))
    (names : T.Weights → T.Randomness → Tape mode → List Token → List Token → RandomizedOracleAlgorithm (ℕ → Bytes))
    (weights : T.Weights) (randomness : T.Randomness) (prompt output : List Token) : RandomizedOracleAlgorithm T.Proof :=
  if claims.relation mode weights prompt output then do
    let tape ← tape
    let names ← names weights randomness tape prompt output
    let files ← (provers.prove mode (provers.secrets provider weights) randomness tape [(prompt, output)] names).asExperimentStep
    pure (other.asProof (files (provers.slot tape 0)).1)
  else pure other.noProof

/-- The name 0 in every slot. -/
def noNames {Weights Randomness Tape : Type} (_ : Weights) (_ : Randomness) (_ : Tape) (_ _ : List Token) : RandomizedOracleAlgorithm (ℕ → Bytes) :=
  pure fun _ => littleEndian 32 0

end FlashProve.Compiler
