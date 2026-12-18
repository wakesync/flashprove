-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Base.Openings
import Proofs.Earlier.Steps
import Proofs.Earlier.VerifierDescription

/-! The notion at fixed public parameters, with the score in the key and optional bits. It is a step of the proofs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

structure Relation where
  (Model Safeguard Request Key Shown : Type)
  Serves : Key → Request → Prop
  IsValid : Key → Model → Safeguard → Request → Prop
  shown : Key → Model → Safeguard → Request → Shown

structure FixedArgument (R : Relation) where
  (CommitKey ProverKey VerifierKey : Type)
  index : DeterministicAlgorithm
    ((CommitKey × CommitKey) × (R.Key → ProverKey × VerifierKey))
  (Commitment CommitProof : Type)
  model : CommitmentScheme R.Model CommitKey Commitment CommitProof
  safeguard :
    CommitmentScheme R.Safeguard CommitKey Commitment CommitProof
  Proof : Type
  verify : VerifierKey → (cm cm' : Commitment) → R.Request → Proof →
    DeterministicAlgorithm Bool

abbrev FixedArgument.Keys {R} (A : FixedArgument R) :
    Type :=
  (A.CommitKey × A.CommitKey) × (R.Key → A.ProverKey × A.VerifierKey)

abbrev FixedArgument.Published {R}
    (A : FixedArgument R) : Type :=
  (A.Commitment × A.CommitProof) × A.Commitment × A.CommitProof

structure FixedArgument.Provider {R}
    (A : FixedArgument R) where
  (ModelState State : Type)
  commitModel : R.Model →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × ModelState)
  commitSafeguard : ModelState → R.Safeguard →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × State)
  modelOpening : ModelState → A.model.Opening
  safeguardOpening : State → A.safeguard.Opening
  prove : A.ProverKey → State → R.Request →
    RandomizedAlgorithm (A.Proof × State)

structure Session {R} (A : FixedArgument R)
    (w : R.Model) (g : R.Safeguard) where
  verifier :
    A.Keys × A.Published → InstanceVerifier (R.Key × R.Request) A.Proof
  environment :
    InstanceView (A.Keys × A.Published) (R.Key × R.Request) A.Proof →
      Option ((R.Key × R.Request) × Unit)
  fair : ∀ view key request,
    environment view = some ((key, request), ()) →
      R.Serves key request ∧ R.IsValid key w g request

def Session.real {R} {A : FixedArgument R} {w g}
    (session : Session A w g) (provider : A.Provider) (k : ℕ) :
    RandomizedAlgorithm
      (InstanceView (A.Keys × A.Published) (R.Key × R.Request) A.Proof) := do
  let keys ← A.index.toRandomized
  let (first, state) ← provider.commitModel w
  let (second, state) ← provider.commitSafeguard state g
  let published := (first, second)
  (session.verifier (keys, published)).steps (.sample · .done)
    (fun state input => .query input fun a => .done (a, state))
    (fun state (key, request) _ =>
      provider.prove (keys.2 key).1 state request)
    session.environment k { key := (keys, published) } state

def FixedArgument.Provider.Complete {R}
    {A : FixedArgument R} (provider : A.Provider)
    (w : R.Model) (g : R.Safeguard) (N : ℕ) : Prop :=
  ∀ hash : Hash,
    (∀ C π state, ((C, π), state) ∈
        ((provider.commitModel w).run hash).support →
      ∀ C' π' state', ((C', π'), state') ∈
        ((provider.commitSafeguard state g).run hash).support →
      ∀ check ∈ [A.model.opens (A.index.evaluate hash).1.1 C w (provider.modelOpening state),
          A.safeguard.opens (A.index.evaluate hash).1.2 C' g (provider.safeguardOpening state'),
          A.model.verify (A.index.evaluate hash).1.1 C π,
          A.safeguard.verify (A.index.evaluate hash).1.2 C' π'],
        check.evaluate hash = true) ∧
    ∀ session : Session A w g,
      ∀ view ∈ ((session.real provider N).run hash).support,
      let (keys, (C, _), C', _) := view.key
      ∀ key request proof, ((key, request), proof) ∈ view.proofs →
        (A.verify (keys.2 key).2 C C' request proof).evaluate hash =
          true

structure RequestWithVerdict where
  (prompt output : List Token)
  verdict : Option ℕ

def HolographicProtocol.claims (P : HolographicProtocol) : Relation where
  Model := P.Weights
  Safeguard := P.Safeguard
  Request := RequestWithVerdict
  Key := P.BatchLayout × ℕ
  Serves := fun (p, _) r => P.Admitted p [⟨r.prompt, r.output, 0⟩]
  IsValid := fun (p, c) w g r =>
    P.ValidOutput w (c :: r.prompt) r.output ∧
      ∀ v ∈ r.verdict, v = P.bits p w g (c :: r.prompt) r.output
  Shown := Unit
  shown _ _ _ _ := ()

structure ProofWithEvidence where
  (copy copy' batch client : Bytes)
  openings : List Bytes

def HolographicProtocol.verifyWithVerdict (P : HolographicProtocol)
    (p : P.BatchLayout) (c : ℕ) (key : IndexKey)
    (cm cm' : Commitment × Bytes)
    (r : RequestWithVerdict) (proof : ProofWithEvidence) :
    DeterministicAlgorithm Bool :=
  let checkCopyOf (cm : Commitment × Bytes) :=
    checkCopy cm.1 cm.2 ((cm.2.drop 34).take 32) (cm.2.drop 66)
  decides (α := Unit) do
    let (statement, copy, sample) ← checkCopyOf cm proof.copy
    let (statement', copy', sample') ← checkCopyOf cm' proof.copy'
    let (slotsRoot, second, outcome, _) ← P.checkBatchString p key
      (← P.drawString) statement copy sample
      statement' copy' sample' proof.batch
    P.checkSlotString p slotsRoot second outcome (c :: r.prompt)
      r.output proof.client
    if r.verdict.isSome then
      let verdicts ←
        P.checkOpenings p slotsRoot second outcome proof.openings
          (allSlots := false)
      guard (verdicts.lookup (slotNumber proof.client) = r.verdict)

def HolographicProtocol.compiled (P : HolographicProtocol) :
    FixedArgument P.claims where
  CommitKey := IndexKey
  ProverKey := P.BatchLayout × ℕ × CommittedIndex
  VerifierKey := P.BatchLayout × ℕ × IndexKey
  index := DeterministicAlgorithm.underOverride workFallback do
    let made ← P.indexer
    let first ← P.weights.indexer
    let second ← P.safeguard.indexer
    pure ((first.key, second.key),
      fun (p, c) => ((p, c, made p), p, c, (made p).key))
  Commitment := Commitment × Bytes
  CommitProof := Bytes
  model := P.weights.scheme false P.drawString
  safeguard := P.safeguard.scheme true P.drawString
  Proof := ProofWithEvidence
  verify := fun (p, c, key) => P.verifyWithVerdict p c key

def HonestProvers.provider {P : HolographicProtocol}
    (H : HonestProvers P) (join : H.Tape → H.Tape → H.Tape) :
    P.compiled.Provider where
  ModelState := P.Weights × H.Tape × Salts × CommitOutput
  commitModel w := do
    let ρ ← H.sampleTape
    let salts ← drawSalts 32
    let made ← withWorkFallback do
      P.weights.commitOutput false false (← P.drawString) w
        (H.modelCommitter w ρ none) salts salts
    pure (P.weights.split made.commitment made.proof, w, ρ, salts, made)
  State := P.Secrets × H.Tape × Salts × CommitOutput × CommitOutput
  commitSafeguard := fun (w, first, _, made) g => do
    let ρ := join first (← H.sampleTape)
    let salts ← drawSalts 32
    let later : Salts := fun (group, index) => salts (4 + group, index)
    let made' ← withWorkFallback do
      P.safeguard.commitOutput true false (← P.drawString) g
        (H.safeguardCommitter (w, g) ρ none) later later
    pure (P.safeguard.split made'.commitment made'.proof,
      (w, g), ρ, later, made, made')
  modelOpening := fun (w, ρ, salts, _) =>
    ((H.modelCommitter w ρ none).randomness, salts)
  safeguardOpening := fun (secrets, ρ, later, _) =>
    ((H.safeguardCommitter secrets ρ none).randomness, later)
  prove := fun (p, c, index) (secrets, ρ, salts, made) r => do
    let texts := [(c :: r.prompt, r.output)]
    let τ ← H.sampleBatchTape p
    let (batch, readers) ← withWorkFallback (P.proveBatch p index made texts
      (H.onlineProver p secrets ρ none τ texts) (← drawSalts 40))
    let evidence := if r.verdict.isSome then [(readers 0).2] else []
    pure (⟨made.1.copy, made.2.copy, batch, (readers 0).1, evidence⟩,
      secrets, ρ, salts, made)

def ProverSetup.provider {models}
    {verifierDescription : ParsedVerifierDescription models}
    {secrets} (proverSetup : ProverSetup verifierDescription secrets) :
    verifierDescription.iop.compiled.Provider :=
  proverSetup.provers.provider fun ρ ρ' ofSafeguard =>
    if ofSafeguard then ρ' ofSafeguard else ρ ofSafeguard

def Fixed.verifierInSteps : Prop :=
  ∀ (P : HolographicProtocol) (hash : Hash)
    (C : Commitment) (p : P.BatchLayout) (key : IndexKey) (c : ℕ)
    (r : RequestWithVerdict) (proofStrings : ProofStrings) (evidence : List Bytes),
    let C' := proofStrings.safeguardCommitment
    let Pass {Secret} (S : Encoding Secret) ofSafeguard C
        (own : SecretStrings) : Prop :=
      let accepts linking proofString := (S.verify ofSafeguard linking
        P.drawString own.key (S.split C proofString).1
        (S.split C proofString).2).evaluate hash
      (S.keyPasses own.key).evaluate hash ∧
        accepts false own.commitString ∧ ∀ link ∈ own.link, accepts true link
    let current {Secret} (S : Encoding Secret) C (own : SecretStrings) :=
      (S.split C (own.link.getD own.commitString)).1
    (P.verify C (c :: r.prompt) r.output (p, key, proofStrings)).evaluate hash ∧
      (∀ v ∈ r.verdict, (P.readOpenings (C, C') (p, key, proofStrings) evidence
        (allSlots := false)).evaluate hash (slotNumber proofStrings.slotString) =
          some v) ↔
    (P.keyPasses p key).evaluate hash ∧
    Pass P.weights false C proofStrings.weights ∧
      Pass P.safeguard true C' proofStrings.safeguard ∧
      (P.verifyWithVerdict p c key (current P.weights C proofStrings.weights)
        (current P.safeguard C' proofStrings.safeguard) r
        ⟨proofStrings.weights.copy, proofStrings.safeguard.copy, proofStrings.batch,
          proofStrings.slotString, evidence⟩).evaluate hash

end Statements
