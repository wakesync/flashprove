-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.KeyedArgument
import Statements.Shared
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The compiler: key generator (indexer) and verifiers.** The _compiler_ turns an IOP $\Pi$ (`HolographicProtocol`) into a preprocessing argument (`PreprocessingArgument`) for a model class of an indexed relation. It is also given maps from the secrets of $\Pi$ to models and to constraints, and from requests to requests to prove (`ProofRequest`).

The indexer makes all keys (`HolographicProtocol.generateKeys`). The key names are the batch layouts. A prover key has the committed index, and a verifier key the index key alone. A key supports the requests that are well formed for $\Pi$ and can form a batch alone at its batch layout.
The commitment schemes are those of the two encodings (`Encoding.scheme`), for the model and the constraints of the secrets (`CommitmentScheme.onTensors`). All parties know $\Pi$ and draw $\Sigma$ themselves (`HolographicProtocol.drawString`). A commit proof records an execution of the commit IOP. With the header in front it is a commit string (`Encoding.readProof`).
The verifier is `HolographicProtocol.verifyRequest`. -/
def HolographicProtocol.compile (P : HolographicProtocol) {R : IndexedRelation}
    (spec : R.Spec) (model : P.Weights → R.Model)
    (constraints : P.Safeguard → R.Constraints)
    (request : R.Request → ProofRequest) : PreprocessingArgument R :=
  { spec
    KeyName := P.BatchLayout, CommitKey := IndexKey
    ProverKey := P.BatchLayout × CommittedIndex
    VerifierKey := P.BatchLayout × IndexKey
    index := P.generateKeys
    Serves p r := let r := request r
      P.WellFormed (0 :: r.prompt) r.output ∧
        P.Admitted p [⟨r.prompt, r.output, 0⟩]
    Commitment := Commitment × Bytes
    CommitProof := Bytes
    model := (P.weights.scheme (ofSafeguard := false) P.drawString).onTensors
      model
    constraints :=
      (P.safeguard.scheme (ofSafeguard := true) P.drawString).onTensors
        constraints
    Proof := RequestProof
    verify := fun (p, key) cm cm' r => P.verifyRequest p key cm cm' (request r) }

/-! **The compiler: the provider.** Honest provers (`HonestProvers`) and a way to join two random tapes give the following provider (`PreprocessingArgument.Provider`), whose domain has all secrets.

It samples a random tape and a table of salts, and computes the _commit output_ of the weights, which contains their commitment and its proof strings (`Encoding.commitOutput`). For this it makes the index of the commit proof again. It publishes the split commit string (`Encoding.split`).
Later it samples a second random tape, which it joins to the first, and a second table of salts, and computes the commit output of the safeguard with the groups of this table from group $4$ on. This may depend on the weights.
The openings are the secrets and the encoding provers' randomness with their salts.
With a new random tape and salts, it proves a request in a batch of its own (`HolographicProtocol.proveBatch`). It refuses no request and doesn't count requests, which an implemented provider has to do. -/
def HolographicProtocol.provider (P : HolographicProtocol) {R : IndexedRelation}
    {spec : R.Spec} {model constraints request}
    (H : HonestProvers P) (join : H.Tape → H.Tape → H.Tape) :
    (P.compile spec model constraints request).Provider :=
  { Model := P.Weights, Constraints := P.Safeguard
    model, constraints, Holds _ _ := True
    ModelState := P.Weights × H.Tape × Salts × CommitOutput
    commitModel _ w := do
      let ρ ← H.sampleTape
      let salts ← drawSalts 32
      let made ← withWorkFallback do
        P.weights.commitOutput (ofSafeguard := false)
          (linking := false) (← P.drawString) w
          (H.modelCommitter w ρ none) salts salts
      pure (P.weights.split made.commitment made.proof, w, ρ, salts, made)
    State := P.Secrets × H.Tape × Salts × ForBoth CommitOutput
    commitConstraints := fun _ (w, first, _, made) g => do
      let ρ := join first (← H.sampleTape)
      let salts ← drawSalts 32
      let later : Salts := fun (group, index) => salts (4 + group, index)
      let made' ← withWorkFallback do
        P.safeguard.commitOutput (ofSafeguard := true)
          (linking := false) (← P.drawString) g
          (H.safeguardCommitter (w, g) ρ none) later later
      pure (P.safeguard.split made'.commitment made'.proof,
        (w, g), ρ, later, made, made')
    modelOpening := fun (w, ρ, salts, _) =>
      (w, (H.modelCommitter w ρ none).randomness, salts)
    constraintsOpening := fun (secrets, ρ, later, _) =>
      (secrets.safeguard, (H.safeguardCommitter secrets ρ none).randomness, later)
    prove := fun (p, index) (secrets, ρ, salts, made) r => do
      let r := request r
      let messages := [(r.score :: r.prompt, r.output)]
      let τ ← H.sampleBatchTape p
      let (batch, readers) ← withWorkFallback
        (P.proveBatch p index made messages
          (H.onlineProver p secrets ρ none τ messages) (← drawSalts 40))
      let (slotString, opening) := readers 0
      pure (⟨made.weights.copy, made.safeguard.copy, batch, slotString, opening⟩,
        secrets, ρ, salts, made) }

/-! **The batch prover.** The _batch prover_ is a prover with a state (`StatefulProver`). Its instances are the disclosed data of proving steps (`DisclosedStep`), and its proofs are step responses (`StepAnswer`). It is given by an IOP, a condition that says which requests are valid for given secrets, honest provers (`HonestProvers`), a chosen proof bound (`ChosenProofBound`) and a set of secrets. A witness is the list of all requests of a batch. The batch prover starts as in `HonestProvers.startBatchProver`, and computes under the proof-of-work fallback (`withWorkFallback`).

At a renewal step it draws a further random tape and new salts for the working copies. It responds with new published proof strings, which have link proofs (`HonestProvers.commitOutputs`, `publishedStrings`).
At a batch step it draws a new random tape and salts, and proves the batch (`HolographicProtocol.proveBatch`), with each score put before its prompt. It responds with the published proof strings and the batch string, and with the client string and the opening for the slot of each disclosed request.
A proving step is admitted if the chosen proof bound admits it (`ChosenProofBound.Admits`) and the following holds. The witness of a renewal step is empty. A batch step meets three conditions.

- Its requests can form a batch at its batch layout.
- Each request that is well formed for the IOP is valid for the secrets, and each other request has score $0$.
- Each disclosed request is the request at its slot in the witness, and is well formed for the IOP. -/
def HolographicProtocol.batchProver (P : HolographicProtocol)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : HonestProvers P) (bound : ChosenProofBound)
    (secrets : Set P.Secrets) :
    StatefulProver P.Keys Publication
      (DisclosedStep P) StepAnswer :=
  { Secrets := secrets
    Witness := List ProofRequest
    State := H.Memory
    start _ x := H.startBatchProver x
    prove := fun keys (x, (ρ, salts), ρ', outputs, published) step requests =>
      match step with
      | none => do
        let ρ' := some (← H.sampleLinkTape)
        let outputs ← withWorkFallback
            (H.commitOutputs x ρ ρ' salts (← drawSalts 32))
        let published := publishedStrings (some published) outputs
        pure ((published, []), x, (ρ, salts), ρ', outputs, published)
      | some (p, disclosed) => do
        let messages := requests.map fun r => (r.score :: r.prompt, r.output)
        let τ ← H.sampleBatchTape p
        let (batch, readers) ← withWorkFallback
            (P.proveBatch p (keys.index p) outputs
          messages (H.onlineProver p x ρ ρ' τ messages) (← drawSalts 40))
        pure (({ published with batch }, 
          disclosed.map fun (slot, _) => readers slot),
          x, (ρ, salts), ρ', outputs, published)
    Admits x earlier step requests :=
      let Formed (r : ProofRequest) := P.WellFormed (0 :: r.prompt) r.output
      bound.Admits earlier step ∧ (step = none → requests = []) ∧
      ∀ p disclosed, step = some (p, disclosed) →
        P.Admitted p (requests.map fun r => ⟨r.prompt, r.output, 0⟩) ∧
        (∀ r ∈ requests, if Formed r then IsValid x.val r else r.score = 0) ∧
        ∀ i r, (i, r) ∈ disclosed → requests[i]? = some r ∧ Formed r }

/-! **Joint batch provers.** The _joint batch prover_ is a prover with a state (`StatefulProver`) that runs several batch provers (`HolographicProtocol.batchProver`) on shared randomness. It is given by

- several IOPs, each with a condition for valid requests and a chosen proof bound,
- joint provers (`JointProvers`), and
- a set of joint secrets.

It draws the shared randomness and starts the batch provers in order (`HonestProvers.startBatchProver`, `inOrder`). An instance is a proving step with the number of a batch prover. This batch prover answers the step, and has to admit it after its own earlier proving steps. -/
def jointProver {n : ℕ} (P : Fin n → HolographicProtocol)
    (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop)
    (bound : Fin n → ChosenProofBound)
    (J : JointProvers P)
    (secrets : Set (∀ i, (P i).Secrets)) :
    StatefulProver (∀ i, (P i).Keys)
      (Fin n → Publication)
      (Σ i, DisclosedStep (P i)) StepAnswer :=
  let Z i := (P i).batchProver (IsValid i) (J.provers i) (bound i) .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := ∀ i, (J.provers i).Memory
    start _ x := do
      let shared ← J.draw
      let started ← inOrder fun i =>
        (J.provers i).startBatchProver (x.val i) (J.use shared i)
      pure (fun i => let (published, _) := started i; published,
        fun i => let (_, memory) := started i; memory)
    prove := fun keys states ⟨i, step⟩ requests => do
      let (answer, state) ← (Z i).prove (keys i) (states i) step requests
      pure (answer, Function.update states i state)
    Admits := fun x earlier ⟨i, step⟩ =>
      (Z i).Admits ⟨x.val i, trivial⟩ (earlier.filterMap fun ⟨j, t⟩ =>
        if h : j = i then some (h ▸ t) else none) step }

end Statements
