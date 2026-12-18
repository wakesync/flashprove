-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.LabelsApart
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.digestFixesLabel : Prop :=
  ∀ {Secret Secret' : Type} (S : Encoding Secret)
    (S' : Encoding Secret') (hash : Hash) (C : Commitment)
    (head head' : Bytes)
    (passes : ∃ ofSafeguard linking draw key π,
      (S.verify ofSafeguard linking draw key (C, head) π).evaluate hash)
    (passes' : ∃ ofSafeguard linking draw key π,
      (S'.verify ofSafeguard linking draw key (C, head') π).evaluate hash),
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash

def Goal.separatorsFixVerifiers : Prop :=
  ∀
    (pp pp' : SeparatedParameters flashProveChecker flashProveTranslator)
    (i i' : ℕ),
    let P := pp.iop
    let P' := pp'.iop
    (flashProveTranslator.checkSeparators pp.description pp.separators
      i).toRandomized.QueryBound 138 ∧
    (let Alone {Secret} (S : Encoding Secret) : Prop :=
      ∀ ofSafeguard secret string r, ∃ r', ∀ string' salts,
        S.commit ofSafeguard string secret (r, salts) =
          S.commit ofSafeguard string' secret (r', salts)
    Alone P.weights ∧ Alone P.safeguard) ∧
    ∀ hash, PassWithoutCollision hash pp pp' i i' →
      (P.weights.proofLabel.length = 192 ∧
        P.safeguard.proofLabel.length = 192 ∧
        ∀ p, P.indexOf p = i →
          let (label, _) := P.describe p; label.length = 128) ∧
      (let Fixed {Secret Secret'} (S : Encoding Secret)
          (S' : Encoding Secret') : Prop :=
        S.label = S'.label → S.proofLabel = S'.proofLabel →
          (S.indexer, S.keyPasses, S.verify) =
            (S'.indexer, S'.keyPasses, S'.verify)
      Fixed P.weights P'.weights ∧ Fixed P.safeguard P'.safeguard) ∧
      (let ofCommits (P : HolographicProtocol) :=
        [P.weights.index, P.safeguard.index].reduceOption
      (∀ I ∈ P.indices[i]?, ∀ I' ∈ P'.indices[i']?, I.label = I'.label →
        I = I' ∧ P.randomString = P'.randomString) ∧
      ∀ I ∈ ofCommits P,
        (∀ I' ∈ ofCommits P', I.label = I'.label → I = I') ∧
        ∀ I' ∈ P'.indices[i']?, I.label ≠ I'.label) ∧
      ∀ p p', P.indexOf p = i → P'.indexOf p' = i' →
        P.describe p = P'.describe p' →
        P.weights.label = P'.weights.label →
        P.safeguard.label = P'.safeguard.label →
        pp.shapes.shape i = pp'.shapes.shape i' ∧
        P.keyPasses p = P'.keyPasses p' ∧
        P.verifyRequest p = P'.verifyRequest p'

end Statements
