-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DescriptionTools
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **Commit keys.** A _commit key_ has a commit-key label, a proof label, possibly the label of an index, and an index key (`IndexKey`). -/
structure CommitKey where
  (label proofLabel : Bytes)
  indexLabel : Option Bytes
  key : IndexKey

/-! **An encoding under a commit key.** The labels of the key take the place of those of the encoding. -/
abbrev Encoding.underKey {Secret : Type} (S : Encoding Secret)
    (k : CommitKey) : Encoding Secret :=
  { S with
    label := k.label, proofLabel := k.proofLabel
    index := S.index.map fun I =>
      { I with label := k.indexLabel.getD I.label } }

/-! **The commitment scheme under commit keys.** An encoding gives a commitment scheme. Under a commit key, its checks are those of the encoding under this key (`Encoding.scheme`). -/
def Encoding.keyedScheme {Secret : Type} (S : Encoding Secret)
    (ofSafeguard : Bool) (draw : DeterministicAlgorithm (List Bytes)) :
    CommitmentScheme Secret CommitKey (Commitment × Bytes) Bytes where
  Opening := S.EncodingRandomness × Salts
  opens k := ((S.underKey k).scheme ofSafeguard draw).opens k.key
  verify k := ((S.underKey k).scheme ofSafeguard draw).verify k.key

/-! **The commit keys of domain separators.** Domain separators and two index keys give a commit key for the weights and one for the safeguard. -/
def DomainSeparators.commitKeys (x : DomainSeparators)
    (keys : ForBoth IndexKey) : ForBoth CommitKey :=
  (⟨x.label, x.proofLabel, x.commitIndexLabels.map (·.weights), keys.weights⟩,
    ⟨x.label', x.proofLabel', x.commitIndexLabels.map (·.safeguard),
      keys.safeguard⟩)

/-! **Relation readers.** A _relation reader_ relates an indexed relation to an IOP. It reads a model and constraints off tensors, and writes each request in the form that IOPs take (`ProofRequest`). -/
structure RelationReader (R : IndexedRelation) where
  model : Tensors → R.Model
  constraints : Tensors → R.Constraints
  request : R.Request → ProofRequest

/-! **The compiler: key generator (indexer) and verifiers.** The _compiler_ turns the IOP $\Pi$ of a keyed IOP (`KeyedIOP`), a relation reader for an indexed relation (`RelationReader`) and an algorithm for domain separators into a preprocessing argument (`PreprocessingArgument`) for a model class of this relation.

The indexer runs the algorithm, and refuses if it does. Under the resulting separators it makes all keys (`HolographicProtocol.makeKeys`), which include the separators. The key names are the batch layouts. A prover key has the committed index, and a verifier key the index key alone. A key supports the requests that are well formed for $\Pi$ and can form a batch alone at its batch layout.
The commitment schemes are those of the two encodings (`Encoding.keyedScheme`), for the model and the constraints that are read off the tensors of the secrets (`CommitmentScheme.onTensors`). All parties know $\Pi$ and draw $\Sigma$ themselves (`HolographicProtocol.drawString`). A commit proof records an execution of the commit IOP. With the header in front it is a commit string (`Encoding.readProof`).
The verifier is `HolographicProtocol.verifyRequest`. -/
def KeyedIOP.compiled (I : KeyedIOP D) {R}
    (read : RelationReader R) (spec : R.Spec)
    (separators : DeterministicAlgorithm (Option DomainSeparators)) :
    PreprocessingArgument R :=
  let P := I.iop
  { spec
    KeyName := P.BatchLayout, CommitKey
    ProverKey := DomainSeparators × P.BatchLayout × CommittedIndex
    VerifierKey := DomainSeparators × P.BatchLayout × IndexKey
    index := do
      let some x ← separators | pure none
      let (commitKeys, made) ← (P.under x).makeKeys
      pure (some (x.commitKeys commitKeys,
        fun p => ((x, p, made p), x, p, (made p).key)))
    Serves p r := let r := read.request r
      P.WellFormed (0 :: r.prompt) r.output ∧
        P.Admitted p [⟨r.prompt, r.output, 0⟩]
    Commitment := Commitment × Bytes
    CommitProof := Bytes
    model := (P.weights.keyedScheme (ofSafeguard := false)
      P.drawString).onTensors
      (read.model <| I.weights ·)
    constraints := (P.safeguard.keyedScheme (ofSafeguard := true)
      P.drawString).onTensors
      (read.constraints <| I.safeguard ·)
    Proof := RequestProof
    verify := fun (x, p, key) cm cm' r =>
      (P.under x).verifyRequest p key cm cm' (read.request r) }

/-! **The compiler: the provider.** Honest provers (`HonestProvers`), a way to join two random tapes and a set of secrets give the following provider (`PreprocessingArgument.Provider`), whose domain is this set.

It samples a random tape and a table of salts, and computes the _commit output_ of the weights under the commit key, which contains their commitment and its proof strings (`Encoding.commitOutput`). For this it makes the index of the commit proof again. It publishes the split commit string (`Encoding.split`).
Later it samples a second random tape, which it joins to the first, and a second table of salts, and computes the commit output of the safeguard with the groups of this table from group $4$ on. This may depend on the weights.
The openings are the secrets and the encoding provers' randomness with their salts.
With a new random tape and salts, it proves a request in a batch of its own (`HolographicProtocol.proveBatch`). It refuses no request and doesn't count requests, which an implemented provider has to do. -/
def KeyedIOP.provider (I : KeyedIOP D) {R}
    (read : RelationReader R) (spec : R.Spec) (separators)
    (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape)
    (secrets : Set I.iop.Secrets) :
    (I.compiled read spec separators).Provider :=
  let P := I.iop
  { Model := P.Weights, Constraints := P.Safeguard
    model := (read.model <| I.weights ·)
    constraints := (read.constraints <| I.safeguard ·)
    Holds w g := (w, g) ∈ secrets
    ModelState := P.Weights × H.Tape × Salts × CommitOutput
    commitModel k w := do
      let ρ ← H.sampleTape
      let salts ← drawSalts 32
      let made ← withWorkFallback do
        (P.weights.underKey k).commitOutput (ofSafeguard := false)
          (linking := false) (← P.drawString) w
          { H.modelCommitter w ρ none with } salts salts
      pure (P.weights.split made.commitment made.proof, w, ρ, salts, made)
    State := P.Secrets × H.Tape × Salts × ForBoth CommitOutput
    commitConstraints := fun k (w, first, _, made) g => do
      let ρ := join first (← H.sampleTape)
      let salts ← drawSalts 32
      let later : Salts := fun (group, index) => salts (4 + group, index)
      let made' ← withWorkFallback do
        (P.safeguard.underKey k).commitOutput (ofSafeguard := true)
          (linking := false) (← P.drawString) g
          { H.safeguardCommitter (w, g) ρ none with } later later
      pure (P.safeguard.split made'.commitment made'.proof,
        (w, g), ρ, later, made, made')
    modelOpening := fun (w, ρ, salts, _) =>
      (w, (H.modelCommitter w ρ none).randomness, salts)
    constraintsOpening := fun (secrets, ρ, later, _) =>
      (secrets.safeguard, (H.safeguardCommitter secrets ρ none).randomness, later)
    prove := fun (x, p, index) (secrets, ρ, salts, made) r => do
      let r := read.request r
      let messages := [(r.score :: r.prompt, r.output)]
      let τ ← H.sampleBatchTape p
      let (batch, readers) ← withWorkFallback
        ((P.under x).proveBatch p index made messages
          (H.onlineProver p secrets ρ none τ messages) (← drawSalts 40))
      let (slotString, opening) := readers 0
      pure (⟨made.weights.copy, made.safeguard.copy, batch, slotString, opening⟩,
        secrets, ρ, salts, made) }

end Statements
