-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ProofServiceOneByOne.lean: when a commit-and-prove service (Face/ProofService) proves one request at a time as an argument
system does, and the simulator of the primitive of Library/ZKCP/Definitions that its simulator gives.
-/
import Face.ProofService
import Face.Final.FurtherZKCPArgument

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.ProofService
variable (S : ProofService) (provider : S.Provider) (mode : S.Mode)

/-- **The service proves one by one** at a mode: on a batch of one request in the relation it does what the argument system at that
mode does, it remembers nothing that matters but the committer's randomness, which "key" reads off its state, and its leak there is a
function of the request, the same at all weights. Requests have the number 0. The last two fields are equations of distributions under each
hash function, the last at every state, reached or not. -/
structure ProvesOneByOne (key : (weights : S.Weights) → (S.service provider weights).State → S.Randomness)
    (leaked : List Token × List Token → S.ClientLeak) : Prop where
  someBatch : 0 < S.limits.batches
  admitted : ∀ weights prompt output, S.relation mode weights prompt output → S.limits.admits mode [⟨0, prompt, output⟩]
  /-- The service proves the request itself. -/
  unchanged : ∀ weights prompt output, S.relation mode weights prompt output →
    S.claimed (S.claimChoice provider) weights mode ⟨0, prompt, output⟩ = ⟨0, prompt, output⟩
  /-- At this provider the leak is a function of the request, the same at all weights. -/
  leaks : ∀ weights prompt output, S.relation mode weights prompt output →
    S.clientLeak (S.claimChoice provider) weights ⟨mode, [(⟨0, prompt, output⟩, true)]⟩ = PMF.pure (leaked (prompt, output), ())
  /-- The start samples the randomness and commits at this mode. -/
  starts : ∀ weights hash,
    ((S.service provider weights).start.run hash).map (fun started => (started.1, key weights started.2.2)) =
      ((S.sampleRandomness provider mode).run hash).map fun randomness => ((S.commit mode weights randomness).evaluate hash, randomness)
  /-- From every state, the proof in the package is the prover's, and the randomness stays. -/
  proves : ∀ weights state prompt output hash, S.relation mode weights prompt output →
    (((S.service provider weights).batch state mode [⟨0, prompt, output⟩]).run hash).map
        (fun made => (S.proof (made.2.1 0), key weights made.2.2)) =
      ((S.prove provider mode weights (key weights state) prompt output).run hash).map (·, key weights state)

variable {S}

/-- The simulator of the primitive: that of the service, at what clients are told, on batches of one request with the number 0, told what
"leaked" says of the request. Of what the service's simulator makes it hands on the commitment and the proof in each package. -/
def argumentSimulator {told : S.ClientAnnouncement} (simulator : ServiceSimulator (S.clientInterface told) S.ClientLeak Unit)
    (mode : S.Mode) (leaked : List Token × List Token → S.ClientLeak) :
    CommitAndProve.Simulator 256 Unit Commitment (List Token × List Token) S.Proof where
  St := simulator.State
  init _ proofCount := (simulator.start proofCount).map fun started => (started.1, started.2.2)
  answer := simulator.query
  prove state text := (simulator.batch state mode [⟨0, text.1, text.2⟩] (leaked text)).map fun made => (S.proof (made.2.1 0), made.2.2)

/-- The first answer to a query in a log. -/
def firstAnswer (log : QueryLog) (input : BitString) : Option Digest := (log.find? fun entry => entry.1 = input).map (·.2)

/-- A simulator of the primitive that keeps the log of its answers and repeats its first answer to a repeated query. It still runs the
given simulator on each query. So no verifier, however many queries it makes, sees two answers to one query. -/
def repeating {PP IVK X Pf : Type} (simulator : CommitAndProve.Simulator 256 PP IVK X Pf) : CommitAndProve.Simulator 256 PP IVK X Pf where
  St := simulator.St × QueryLog
  init pp proofCount := (simulator.init pp proofCount).map fun started => (started.1, started.2, [])
  answer state input := (simulator.answer state.1 input).map fun answered =>
    let answer := (firstAnswer state.2 input).getD answered.1
    (answer, answered.2, state.2 ++ [(input, answer)])
  prove state x := (simulator.prove state.1 x).map fun made => (made.1, made.2, state.2)

end VerifiableInference.ProofService
