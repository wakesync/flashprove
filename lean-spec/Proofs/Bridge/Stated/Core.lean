-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- Written by a script: the types of the theorems of Theorems/Surface/Core.lean. -/
import Statements.Surface.Code.Boxes
import Statements.Surface.Slots

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.publishedArgumentsAreKnowledgeSound : Prop :=
    ∃ X : PublishedExtractors, ∀ files,
    let S := publishedProtocols files
    (∀ name, let P := S name
      (let E := ignoringHeader (X.model name)
      let E' := ignoringHeader (X.constraints name)
      P.argument.IsBinding E E' knowledgeError ∧
        P.argument.IsKnowledgeSound E E' knowledgeError) ∧
      BindsToValues (P.iop.commit P.iop.weights) P.model (X.model name)
        bindingError ∧
      BindsToValues (P.iop.commit P.iop.safeguard) P.constraints
        (X.constraints name) bindingError) ∧
    S.AreKnowledgeSoundForMany X knowledgeErrorForMany

def New.publishedArgumentsAreComplete : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    let A := P.argument
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧
      ∀ n size, (n, size) ∈ name.claim.lengthsAndBatchSizes →
        ∃ key, ∀ M B r, (classRelation P.spec).Holds M B r →
          r.text.length + B.addedTokens < n → A.Supports key [some r]) ∧
    (¬ name.IsRestricted → P.provers.Nonempty) ∧
    ∀ H ∈ P.provers, let prover := P.argumentProver H
      prover.QueryBound (2 ^ 55) ∧ ∀ bound, prover.IsComplete bound

def New.publishedArgumentsAreZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator, ∀ H ∈ P.provers,
      ((P.argumentProver H).stateful bound).IsZeroKnowledge P.argument.index
        simulator (zeroKnowledgeError bound.links)

def New.explicitVerifiersDecideAsCompiled : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := (publishedProtocols files name).iop
    ∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      ((∀ p, ∃ i bytes, read i bytes = some p) ∧
        ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧
          P.layoutBytes p = bytes.getD []) ∧
      ∀ i bytes key C C' shared requests bySlot,
        let passes (check : P.Proof → Check Unit) : Bool :=
          ∃ p ∈ read i bytes, (check ⟨p, key, shared⟩).Passes blake2bHash
        let accepted : ProofRequest × SlotProof → Bool
          | (r, part) => passes (P.checkAll C C' r · part)
        let opened x := passes (P.checkWithoutMessages C C' x)
        explicitVerifier files name i bytes key C C' shared requests bySlot =
          (requests.map accepted, bySlot.map opened)

def New.publishedKeysPass : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := (publishedProtocols files name).iop
    ∀ hash, let keys := P.generateKeys.evaluate hash
      (∀ p, (P.keyPasses p (keys.verifierKey p)).evaluate hash = true) ∧
      (P.weights.checkKey keys.modelKey).Passes hash ∧
      (P.safeguard.checkKey keys.constraintsKey).Passes hash

def New.checkAllInSteps : Prop :=
  ∀ (P : HolographicIOP) (hash : Hash)
    (C C' : Commitment) (r : ProofRequest) (p : P.BatchLayout)
    (key : IndexKey) (π : SharedProof) (part : SlotProof),
    let Pass {role Secret} (S : Encoding role Secret) C
        (own : SecretStrings) : Prop :=
      (P.acceptsCommitString S C
        (own.key, own.commitString)).evaluate hash = true ∧
      ∀ link ∈ own.link,
        let ((first, _), (cm, proof)) :=
          (S.split C own.commitString, S.split C link)
        ((P.commitmentScheme S id).links own.key first cm
          proof).evaluate hash = true
    let current {role Secret} (S : Encoding role Secret) C
        (own : SecretStrings) :=
      let (cm, _) := S.split C (own.link.getD own.commitString); cm
    (P.checkAll C C' r ⟨p, key, π⟩ part).Passes hash ↔
      (P.keyPasses p key).evaluate hash = true ∧
      Pass P.weights C π.weights ∧
      Pass P.safeguard C' π.safeguard ∧
      (P.verifyRequest p key (current P.weights C π.weights)
        (current P.safeguard C' π.safeguard) r
        (π.weights.copy, π.safeguard.copy, π.batch)
        part).evaluate hash = true

def New.publishedChecksAreBoundedAndPartsNameSlots : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    (∀ C C' proof,
      (∀ r part, (P.iop.checkAll C C' r proof
        part).run.toRandomized.QueryBound (2 ^ 49)) ∧
      ∀ x, (P.iop.checkWithoutMessages C C' x
        proof).run.toRandomized.QueryBound (2 ^ 49)) ∧
    ((∀ w ρ, (P.iop.commit P.iop.weights w
        ρ).toRandomized.QueryBound (2 ^ 50)) ∧
      ∀ g ρ, (P.iop.commit P.iop.safeguard g
        ρ).toRandomized.QueryBound (2 ^ 50)) ∧
    ∀ H ∈ P.provers, ∀ hash p key state batch proof part next,
      ((proof, part), next) ∈
        (((P.argumentProver H).prove p key state batch).run hash).support →
      ∀ slot < 2 ^ 32,
        let (slotString, _) := part slot; slotNumber slotString = slot

end Statements.Surface
