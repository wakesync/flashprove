-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- Written by a script: the types of the theorems of Theorems/Surface/Refined.lean. -/
import Statements.Surface.Code.Boxes
import Statements.Surface.Refined
import Statements.Surface.Batches
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.publishedWeightsAreInteroperable : Prop :=
    ∃ X : PublishedExtractors, ∀ files,
    let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let (P, s) := ((S name).iop, (S name).spec)
    let Submission := ProofRequest × P.Proof × SlotProof
    let respond C C' : Submission → DeterministicAlgorithm Bool
      | (r, proof, part) => decides (P.checkAll C C' r proof part)
    ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
        (Commitment × Commitment) tC (BoundedAdaptive tP k Submission Bool)),
      Pr (do
          let (((C, C'), state), tr) ←
            (adversary.firstStage ()).val.withTrace
          let responses ←
            (adversary.secondStage state).val.submissions (respond C C')
          pure (∃ r rest, ((r, rest), true) ∈ responses ∧
            ¬ ∃ M ∈ X.model name C tr, ∃ B ∈ X.constraints name C' tr,
              ∃ y, encode s y = r ∧ (classRelation s).Holds M B y))
        ≤ knowledgeErrorForOneProtocol tC tP k

def New.explicitVerifiersAcceptHonestProofs : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    let keys := P.iop.generateKeys.evaluate blake2bHash
    ∀ bound, name.claim.bound.Covers bound → ∀ H ∈ P.provers,
    ∀ secrets C C' first steps, (((C, C'), first), steps) ∈
      (P.iop.batchProver P.IsValid H bound).possibleRuns
        blake2bHash keys secrets →
    ∀ p disclosed D' shared parts,
      (.prove p disclosed, (D', shared), parts) ∈ steps →
      let (_, requests) := disclosed.unzip
      ∃ bytes,
        explicitVerifier files name (P.iop.indexOf p) bytes
            (keys.verifierKey p) C C' shared (requests.zip parts) [] =
          (.replicate disclosed.length true, [])

end Statements.Surface
