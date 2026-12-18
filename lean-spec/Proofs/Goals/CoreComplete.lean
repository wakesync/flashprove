-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.VerifierCall
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.indexerMakesKeys : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    let P := pp.iop
    (∀ hash, ∀ keys ∈ pp.checkedKeys.evaluate hash, ∀ p,
      ∀ check ∈ [P.keyPasses p (keys.indexKey p),
          P.weights.keyPasses keys.commitKeys.weights,
            P.safeguard.keyPasses keys.commitKeys.safeguard],
        check.evaluate hash = true) ∧
    (pp.published.separatorsPass.evaluate blake2bHash ∧
      let I := pp.published.translated
      ∀ p, (I.iop.index p).isSome ∧
        ∀ check ∈ [I.iop.keyPasses p (I.key p),
            I.iop.weights.keyPasses (I.commitKey p (ofSafeguard := false)),
            I.iop.safeguard.keyPasses (I.commitKey p (ofSafeguard := true))],
          check.evaluate blake2bHash = true) ∧
    ∀ linking draw draw' key cm π hash,
      let first draw := P.weights.verify (ofSafeguard := false) linking draw key
        cm π
      let second draw := P.safeguard.verify (ofSafeguard := true) linking draw
        key cm π
      (first draw).evaluate hash = (first draw').evaluate hash ∧
        (second draw).evaluate hash = (second draw').evaluate hash

def Goal.executableIsTheVerifier : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (build : ℕ) (logging : Bool) (i : Fin pp.shapes.variants)
    (batchLayout C proof requests),
    runVerifier pp.description build logging i batchLayout C proof
        requests =
      pp.published.translated.answer i batchLayout C proof
        requests

def Goal.checkAllInSteps : Prop :=
  ∀ (P : HolographicProtocol) (hash : Hash)
    (C C' : Commitment) (r : ProofRequest) (p : P.BatchLayout)
    (key : IndexKey) (π : ProofStrings) (opening : Bytes),
    let Pass {Secret} (S : Encoding Secret) ofSafeguard C
        (own : SecretStrings) : Prop :=
      let accepts linking proofString :=
        let (cm, proof) := S.split C proofString
        (S.verify ofSafeguard linking P.drawString own.key cm
          proof).evaluate hash
      (S.keyPasses own.key).evaluate hash ∧
        accepts (linking := false) own.commitString ∧
        ∀ link ∈ own.link, accepts (linking := true) link
    let current {Secret} (S : Encoding Secret) C (own : SecretStrings) :=
      let (cm, _) := S.split C (own.link.getD own.commitString); cm
    (decides (P.checkAll C C' r (p, key, π) opening)).evaluate hash ↔
      π.safeguardCommitment = C' ∧ (P.keyPasses p key).evaluate hash ∧
      Pass P.weights (ofSafeguard := false) C π.weights ∧
      Pass P.safeguard (ofSafeguard := true) C' π.safeguard ∧
      (P.verifyRequest p key (current P.weights C π.weights)
        (current P.safeguard C' π.safeguard) r
        ⟨π.weights.copy, π.safeguard.copy, π.batch, π.slotString,
          opening⟩).evaluate hash

def Goal.fewQueries [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    pp.checkedKeys.toRandomized.QueryBound (2 ^ 54) ∧
    ∀ C C' r proof opening,
      (pp.iop.checkAll C C' r proof opening).run.toRandomized.QueryBound
        (2 ^ 49)

end Statements
