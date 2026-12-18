-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Core
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **Disclosed data of proving steps.** A _proving step_ of a batch prover is a _batch step_, which proves a batch, or a _renewal step_, which renews the working copies (`Encoding`). The _disclosed data_ of a batch step consist of its batch layout and a list of _disclosed requests_ with their slots. Of a renewal step, only that it happens is disclosed. -/
abbrev DisclosedStep (P : HolographicProtocol) : Type :=
  Option (P.BatchLayout × List (ℕ × ProofRequest))

/-! **Step responses.** A _step response_ consists of a proof-string tuple (`ProofStrings`) and a list of pairs of a client string and an opening. A batch prover leaves the client string in the tuple empty, and gives one pair for each disclosed request. -/
abbrev StepAnswer : Type :=
  ProofStrings × List (Bytes × Bytes)
abbrev StepAnswer.strings : StepAnswer → ProofStrings
  | (strings, _) => strings
abbrev StepAnswer.pairs : StepAnswer → List (Bytes × Bytes)
  | (_, pairs) => pairs

/-! **Publications of a batch prover.** A batch prover _publishes_ the commitment to the weights, and a proof-string tuple (`ProofStrings`), which includes the commitment to the safeguard. -/
abbrev Publication : Type := Commitment × ProofStrings
abbrev Publication.commitment : Publication → Commitment
  | (commitment, _) => commitment
abbrev Publication.strings : Publication → ProofStrings
  | (_, strings) => strings

/-! **Chosen bounds within a proof bound.** A proof bound (`ProofBound`) _dominates_ a chosen proof bound (`ChosenProofBound`) if it has at least as many link proofs and at least as many batches. -/
def ProofBound.Covers (A : ProofBound) (bound : ChosenProofBound) : Prop :=
  bound.links ≤ A.links ∧ bound.batches ≤ A.batches

/-! **Admitted proving steps.** After earlier proving steps (`DisclosedStep`), a chosen proof bound _admits_ the following steps.

- It admits a renewal step if the number of earlier renewal steps is less than its number of link proofs.
- It admits a batch step if the number of batch steps since the last renewal step, or since the start, is less than its number of batches. -/
def ChosenProofBound.Admits {α : Type} (bound : ChosenProofBound)
    (earlier : List (Option α)) : Option α → Prop
  | none => earlier.countP (·.isNone) < bound.links
  | some _ => (earlier.rtakeWhile (·.isSome)).length < bound.batches

/-! **Query-free sampling.** Honest provers (`HonestProvers`) have _query-free sampling_ if they make no hash query when they draw a random tape. -/
def HonestProvers.DrawWithoutQueries {P : HolographicProtocol}
    (H : HonestProvers P) : Prop :=
  H.sampleTape.QueryBound 0 ∧ H.sampleLinkTape.QueryBound 0 ∧
    ∀ p, (H.sampleBatchTape p).QueryBound 0

/-! **The memory of a batch prover.** A batch prover remembers its secrets, the random tape and the salts of the commitments, the random tape of the latest renewal step if there was one, and the latest commit outputs (`CommitOutput`) and published proof strings. -/
abbrev HonestProvers.Memory {P} (H : HonestProvers P) : Type :=
  P.Secrets × (H.Tape × Salts) × Option H.LinkTape ×
    (ForBoth CommitOutput) × ProofStrings

/-! **The start of a batch prover.** A batch prover draws a random tape and salts, computes the commit outputs of both secrets (`HonestProvers.commitOutputs`) under the proof-of-work fallback, and publishes the commitment to weights and the published proof strings (`publishedStrings`). If a function on random tapes and salts is given, it is applied to the drawn ones first. -/
def HonestProvers.startBatchProver {P} (H : HonestProvers P) (x : P.Secrets)
    (f : H.Tape × Salts → H.Tape × Salts := id) :
    RandomizedAlgorithm (Publication × H.Memory) := do
  let (ρ, salts) := f (← H.sampleTape, ← drawSalts 32)
  let outputs ← withWorkFallback (H.commitOutputs x ρ none salts salts)
  let published := publishedStrings none outputs
  pure ((outputs.weights.commitment, published),
    x, (ρ, salts), none, outputs, published)

/-! **The batch prover.** The _batch prover_ is a prover with a state (`StatefulProver`). Its instances are the disclosed data of proving steps (`DisclosedStep`), and its proofs are step responses (`StepAnswer`). It is given by a keyed IOP (`KeyedIOP`), a condition that says which requests are valid for given tensors, honest provers (`HonestProvers`), a chosen proof bound (`ChosenProofBound`) and a set of secrets. A witness is the list of all requests of a batch. The batch prover starts as in `HonestProvers.startBatchProver`, and computes under the proof-of-work fallback (`withWorkFallback`).

At a renewal step it draws a further random tape and new salts for the working copies. It responds with new published proof strings, which have link proofs (`HonestProvers.commitOutputs`, `publishedStrings`).
At a batch step it draws a new random tape and salts, and proves the batch (`HolographicProtocol.proveBatch`), with each score put before its prompt. It responds with the published proof strings and the batch string, and with the client string and the opening for the slot of each disclosed request.
A proving step is admitted if the chosen proof bound admits it (`ChosenProofBound.Admits`) and the following holds. The witness of a renewal step is empty. A batch step meets three conditions.

- Its requests can form a batch at its batch layout.
- Each request that is well formed for the IOP is valid for the tensors of the secrets, and each other request has score $0$.
- Each disclosed request is the request at its slot in the witness, and is well formed for the IOP. -/
def KeyedIOP.batchProver (I : KeyedIOP D)
    (IsValid : Tensors → Tensors → ProofRequest → Prop)
    (H : HonestProvers I.iop) (bound : ChosenProofBound)
    (secrets : Set I.iop.Secrets) :
    StatefulProver I.iop.Keys Publication
      (DisclosedStep I.iop) StepAnswer :=
  let P := I.iop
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
        (∀ r ∈ requests, if Formed r
          then IsValid (I.weights x.val.weights) (I.safeguard x.val.safeguard) r
          else r.score = 0) ∧
        ∀ i r, (i, r) ∈ disclosed → requests[i]? = some r ∧ Formed r }

/-! **Passing disclosed proofs.** Take secrets, a hash function, two commit keys and an index key for each batch layout. In a view of a batch prover (`InstanceView`), _the disclosed proofs pass_ if the following conditions hold.

- The published commitments open to the secrets (`HolographicProtocol.Opens`).
- The proof-string tuple in each step response (`StepAnswer`) has the given commit keys.
- At a renewal step, the strings of both commitments have a link proof and pass their check (`Encoding.checkStrings`) for the published commitments.
- At a batch step, the proof-string tuple has the published commitment to the safeguard. The step response has one client string with an opening for each disclosed request, in order. The client's slot (`slotNumber`) is the slot at which the request is disclosed. With this client string and opening, the request passes the full request check (`HolographicProtocol.checkAll`) for the published commitments, under the index key of the batch layout. -/
def HolographicProtocol.DisclosedPass (P : HolographicProtocol)
    (secrets : P.Secrets) (hash : Hash)
    (commitKeys : ForBoth IndexKey) (key : P.BatchLayout → IndexKey)
    (view : InstanceView Publication (DisclosedStep P)
      StepAnswer) : Prop :=
  let (C, C') := (view.key.commitment, view.key.strings.safeguardCommitment)
  P.Opens secrets hash (C, C') ∧
  ∀ step strings own, (step, strings, own) ∈ view.proofs →
    (strings.weights.key, strings.safeguard.key) = commitKeys ∧
    match step with
    | none => strings.weights.link.isSome ∧ strings.safeguard.link.isSome ∧
        (decides (α := Unit) do
          let string ← P.drawString
          let _ ← P.weights.checkStrings (ofSafeguard := false) string C
            strings.weights
          let _ ← P.safeguard.checkStrings (ofSafeguard := true) string C'
            strings.safeguard
          ).evaluate hash
    | some (p, disclosed) => strings.safeguardCommitment = C' ∧
      List.Forall₂ (fun (slot, r) (slotString, opening) =>
        slotNumber slotString = slot ∧
        (decides (P.checkAll C C' r (p, key p, { strings with slotString })
          opening)).evaluate hash) disclosed own

end Statements
