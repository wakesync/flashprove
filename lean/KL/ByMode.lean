-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ByMode.lean: one request a proof, at a mode that the request picks, as a commit-and-prove argument. After KL/SharedBatchCore and KL/LinkCore. -/
import KL.SharedBatchCore
noncomputable section
open scoped ENNReal Classical
open VerifiableInference
namespace FlashProve.Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Ix Pf : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (pick : List Token × List Token → T.Mode) (wrap : T.Mode → ProofFiles → Pf)
def Honest.commitOnce (secrets : Secrets) : RandomizedOracleAlgorithm (Commitment × Secrets × T.Randomness) := do
  let randomness ← honest.sample
  let (commitment, _) ← (honest.release honest.first secrets randomness).asExperimentStep
  pure (commitment, secrets, randomness)
def Honest.proveAlone (key : Secrets × T.Randomness) (text : List Token × List Token) : RandomizedOracleAlgorithm Pf := do
  let tape ← honest.seededTape (pick text)
  let files ← (honest.prove (pick text) key.1 key.2 tape [text] fun _ => littleEndian 32 0).asExperimentStep
  pure (wrap (pick text) (files 0).1)
/-- **The argument**, with a given verifier. C and P are the service's, and read the hash function through the rule. -/
def Honest.argumentByMode (rule : HashRule) (secrets : Ix → Secrets) (V : Commitment → List Token × List Token → Pf → CommitAndProve.OracleAlgorithm 256 Bool) :
    CommitAndProve.Argument 256 Ix (List Token × List Token) Unit Commitment (Secrets × T.Randomness) Pf where
  C i := ((honest.commitOnce (secrets i)).underRule rule).toCommitAndProve
  P key text _ := ((honest.proveAlone pick wrap key text).underRule rule).toCommitAndProve
  V := V
/-- **The simulator** is the compiler's. -/
def Honest.simulatorByMode : CommitAndProve.Simulator 256 Unit Commitment (List Token × List Token) Pf where
  St := honest.simulator.State
  init _ proofs := (honest.simulator.start proofs).map fun started => (started.1, started.2.2)
  answer := honest.simulator.query
  prove state text := (honest.simulator.batch state (pick text) [⟨0, text.1, text.2⟩] ([true], [0])).map fun made =>
    (wrap (pick text) ((made.2.1 0).2.elim CodeToy.Argument.noFiles fun client => { made.1.1 with client }), made.2.2)
end FlashProve.Compiler
