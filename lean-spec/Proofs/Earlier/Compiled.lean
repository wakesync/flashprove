-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Compiled
import Proofs.Earlier.Executable
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **The compiler: key generator (indexer) and verifiers.** The _compiler_ turns the IOP $\Pi$ of a keyed IOP into a preprocessing argument (`PreprocessingArgument`) for a model class of any indexed relation on tensors and requests.

The indexer, or key generator, refuses unless a given test passes. Then it makes all keys (`HolographicProtocol.makeKeys`). Keys are named by batch layouts. A prover key has the committed index, and a verifier key the index key alone. A key serves the requests that are well formed for $\Pi$ and can form a batch alone.
The commitment schemes are those of the two encodings (`Encoding.scheme`, `CommitmentScheme.onTensors`). All parties know $\Pi$ and draw $\Sigma$ themselves (`HolographicProtocol.drawString`). A commit proof is a run of the commit IOP. With the head in front it is a commit string (`Encoding.readProof`).
The verifier is `HolographicProtocol.verifyRequest`. -/
def KeyedIOP.oldCompiled (I : KeyedIOP D)
    {Spec IsModel AreConstraints IsValid} (spec : Spec)
    (test : DeterministicAlgorithm Bool) :
    PreprocessingArgument ⟨Spec, Tensors, Tensors, ProofRequest,
      IsModel, AreConstraints, IsValid⟩ :=
  let P := I.iop
  { spec
    KeyName := P.BatchLayout
    CommitKey := IndexKey
    ProverKey := P.BatchLayout × CommittedIndex
    VerifierKey := P.BatchLayout × IndexKey
    index := do
      unless ← test do return none
      let (commitKeys, made) ← P.makeKeys
      pure (some (commitKeys, fun p => ((p, made p), p, (made p).key)))
    Serves p (r : ProofRequest) := P.WellFormed (0 :: r.prompt) r.output ∧
      P.Admitted p [⟨r.prompt, r.output, 0⟩]
    Commitment := Commitment × Bytes
    CommitProof := Bytes
    model := (P.weights.scheme (ofSafeguard := false) P.drawString).onTensors
      I.weights
    constraints :=
      (P.safeguard.scheme (ofSafeguard := true) P.drawString).onTensors
        I.safeguard
    Proof := RequestProof
    verify := fun (p, key) => P.verifyRequest p key }

/-! **The compiler: the provider.** Honest provers (`HonestProvers`), a way to join two tapes and a set of secrets give the following provider (`PreprocessingArgument.Provider`).

It samples a tape and a table of salts, and computes the _commit output_ of the weights, which holds their commitment and its proof strings (`Encoding.commitOutput`). For this it makes the index of the commit proof again. It publishes the split proof string (`Encoding.split`).
Later it samples a second tape, which it joins to the first, and a second table of salts, and computes the commit output of the safeguard with the later groups of this table. This may depend on the weights.
The openings are the secrets and the committers' randomness with their salts.
With a new tape and salts, it proves a request in a batch of its own (`HolographicProtocol.proveBatch`). It refuses nothing and doesn't count requests, which a real provider has to do. -/
def KeyedIOP.oldProvider (I : KeyedIOP D)
    {Spec IsModel AreConstraints IsValid} (spec : Spec) (test)
    (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape)
    (secrets : Set I.iop.Secrets) : (@I.oldCompiled D Spec IsModel
      AreConstraints IsValid spec test).Provider :=
  let P := I.iop
  { Model := P.Weights, Constraints := P.Safeguard
    model := I.weights, constraints := I.safeguard
    Holds w g := (w, g) ∈ secrets
    ModelState := P.Weights × H.Tape × Salts × CommitOutput
    commitModel _ w := do
      let ρ ← H.sampleTape
      let salts ← drawSalts 32
      let made ← withWorkFallback do
        P.weights.commitOutput false false (← P.drawString) w
          (H.modelCommitter w ρ none) salts salts
      pure (P.weights.split made.commitment made.proof, w, ρ, salts, made)
    State := P.Secrets × H.Tape × Salts × CommitOutput × CommitOutput
    commitConstraints := fun _ (w, first, _, made) g => do
      let ρ := join first (← H.sampleTape)
      let salts ← drawSalts 32
      let later : Salts := fun (group, index) => salts (4 + group, index)
      let made' ← withWorkFallback do
        P.safeguard.commitOutput true false (← P.drawString) g
          (H.safeguardCommitter (w, g) ρ none) later later
      pure (P.safeguard.split made'.commitment made'.proof,
        (w, g), ρ, later, made, made')
    modelOpening := fun (w, ρ, salts, _) =>
      (w, (H.modelCommitter w ρ none).randomness, salts)
    constraintsOpening := fun (secrets, ρ, later, _) =>
      (secrets.2, (H.safeguardCommitter secrets ρ none).randomness, later)
    prove := fun (p, index) (secrets, ρ, salts, made) (r : ProofRequest) => do
      let messages := [(r.score :: r.prompt, r.output)]
      let τ ← H.sampleBatchTape p
      let (batch, readers) ← withWorkFallback
          (P.proveBatch p index made messages
        (H.onlineProver p secrets ρ none τ messages) (← drawSalts 40))
      pure (⟨made.1.copy, made.2.copy, batch, (readers 0).1, (readers 0).2⟩,
        secrets, ρ, salts, made) }

end Statements
