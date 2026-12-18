-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Statements.FinalStatements
import Proofs.Earlier.Honest
import Proofs.Earlier.SoundOnRequests
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The system at any score.** Honest provers $H$ (`HonestProvers`) give the following argument system (`ArgumentSystem`), their _system at any score_.

Weights together with a safeguard take the place of the weights. Each prompt begins with its score, which the model doesn't read. There are no public parameters.
The committer samples a tape and a table of salts, and computes the commitment to the weights (`HolographicProtocol.commit`).
The first version's definitions have one commitment and no bits in a request, so a proof brings the bits and their opening. The prover adds the safeguard's bits to the request, and proves it alone if it holds (`HolographicProtocol.Holds`, `HonestProvers.proveAlone`). Otherwise all parts of the proof but the batch layout are empty.
The verifier runs all checks (`HolographicProtocol.checkAll`), with the commitment to the safeguard that the proof names. -/
def HonestProvers.system {P : HolographicProtocol}
    (H : HonestProvers P) : ArgumentSystem where
  Weights := P.Secrets
  nextToken := fun (w, _) x => P.nextToken w x.tail
  PublicParameters := Unit
  publicParameters _ := ()
  CommitmentRandomness := H.Tape × Salts
  sampleCommitmentRandomness := do
    pure (← H.sampleTape, ← drawSalts 32)
  commit := fun (w, _) (ρ, salts) =>
    P.commit w ((H.modelCommitter w ρ none).randomness, salts)
  Proof := P.Proof × ℕ × Bytes
  prove := fun (w, g) ρ x y => do
    let p := H.alone (x, y)
    let r : ProofRequest := ⟨x.tail, y, x.headD 0, P.bits p w g x y⟩
    if P.Holds p w g r then
      let (π, opening) ← H.proveAlone (w, g) ρ p r
      pure ((p, π), r.bits, opening)
    else pure ((p, {}, .empty), 0, [])
  verify := fun C x y (π, bits, opening) =>
    decides (P.checkAll C π.2.2.safeguardCommitment
      ⟨x.tail, y, x.headD 0, bits⟩ π opening)

/-! **What the compiler takes.** The compiler takes a protocol (`HolographicProtocol`), its honest provers (`HonestProvers`), a score, and a safeguard. Only the honest committer and prover use the safeguard. -/
structure Compilable where
  protocol : HolographicProtocol
  provers : HonestProvers protocol
  score : ℕ
  safeguard : protocol.Safeguard

/-! **The compiler, in the first version's terms.** The _compiler_ maps its input to the system at any score (`HonestProvers.system`) with the safeguard and the score fixed. Prompts are written without their score, which the prover and the verifier add. -/
def compile (input : Compilable) : ArgumentSystem :=
  let S := input.provers.system
  { S with
    Weights := input.protocol.Weights
    publicParameters := fun _ => ()
    nextToken := input.protocol.nextToken
    commit w := S.commit (w, input.safeguard)
    prove w ρ x := S.prove (w, input.safeguard) ρ (input.score :: x)
    verify C x := S.verify C (input.score :: x) }

/-! **The public setup.** A _public setup_ is fixed before the hash function is sampled. It consists of the following.

The verifier description determines the model, the protocol, and the greatest length of a text. It passes its validity checks and names one of this page's models (`ParsedVerifierDescription`). The validity checks are programs, and this page treats them as black boxes.
A score below $42$ that is divisible by $7$ states the policy of exact match (`SpecOnTensors.MeetsScore`). If it isn't listed, no request is served (`PublicSetup.Serves`, `requestsExist`). -/
structure PublicSetup where
  verifierDescription : ParsedVerifierDescription
  score : ℕ
  exactMatch : score < 42 ∧ 7 ∣ score

/-! **Providers for a public setup.** A _provider_ for a public setup consists of provers for its protocol (`HonestProvers`) and a safeguard, to which it commits beside the weights. There is no condition on the provers. That a safeguard exists is shown only for a verifier description with a prover description (`Proved.witnessesExist`), but soundness needs no provider (`bindingAndSound`). -/
structure Provider (setup : PublicSetup) where
  provers : HonestProvers setup.verifierDescription.iop
  safeguard : setup.verifierDescription.iop.Safeguard

/-! **FlashProve at a public setup: the input to the compiler.** _FlashProve_ at a public setup (`PublicSetup`) with a provider is the input to the compiler (`Compilable`) that consists of the protocol of the verifier description (`ParsedVerifierDescription.iop`), the score, and the provider's provers and safeguard. The compiled verifier doesn't depend on the provider. -/
def oldFlashProve (setup : PublicSetup) (provider : Provider setup) :
    Compilable where
  protocol := setup.verifierDescription.iop
  score := setup.score
  provers := provider.provers
  safeguard := provider.safeguard

/-! **Requests that a setup serves.** Let a batch layout be given for each request on its own. A public setup _serves_ a prompt with output tokens if, with the setup's score, it is well formed (`Parameters.WellFormed`) for some length variant of the verifier description, and its batch layout allows score and temperature (`HolographicProtocol`). -/
def PublicSetup.Serves (setup : PublicSetup)
    (alone : List Token × List Token →
      setup.verifierDescription.iop.BatchLayout)
    (prompt output : List Token) : Prop :=
  let P := setup.verifierDescription.iop
  let x := setup.score :: prompt
  P.WellFormed x output ∧ P.Allows (alone (x, output)) x

/-! **The empty proof.** A proof is _empty_ if its index key, its strings (`ProofStrings.empty`), its bits and its opening are. -/
def isNoProof {P : HolographicProtocol} (proof : P.Proof × ℕ × Bytes) :
    Prop :=
  proof.1.2 = ({}, ProofStrings.empty) ∧ proof.2 = (0, [])

end Statements
