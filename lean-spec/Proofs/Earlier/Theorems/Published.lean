-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Proofs.Family.Expand
import Proofs.Family.PublishedBatches
import Proofs.Family.PublishedClaims
import Proofs.Family.PublishedKeys
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The secrets that can be committed are the members of the model class, up to equivalence.** Take a published protocol.

The models and constraint sets of the secrets of its IOP are members of the model class (`classRelation`).
Each member model is represented by some weights (`ExplicitProtocol.Represents`).
The IOP has secrets. The rest is for a protocol that isn't restricted (`Published.restricted`). For all secrets, some key of the argument supports a valid request as a batch of its own. Let a valid request have the sum level $0$ (`KL.Eval.Score`). Then there are a valid request with the same score and a replacement for its output with two properties. Some key so supports the altered request with some safeguard bits, and no safeguard bits make the altered request valid. -/
theorem publishedSecretsAreMembers
    (files : AuxiliaryFiles) (name : Published) :
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    ((∀ w, KL.Eval.IsMember s (P.model w)) ∧
      ∀ g, classRelation.AreConstraints s (P.constraints g)) ∧
    (∀ M, KL.Eval.IsMember s M → ∃ w, P.Represents w M) ∧
    Nonempty P.iop.Secrets ∧ ∀ w g, name ∉ Published.restricted →
      let IsValid := classRelation.IsValid s (P.model w) (P.constraints g)
      (∃ key r, P.batchArgument.Serves key [some r] ∧ IsValid r) ∧
      ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
        IsValid r' ∧ r'.score = r.score ∧
        (∃ key bits,
          P.batchArgument.Serves key [some { r' with reply, bits }]) ∧
        ∀ bits, ¬ IsValid { r' with reply, bits } := by
  with_reducible_and_instances exact @Bridged.publishedSecretsAreMembers _ files name

/-! **The indexer's keys pass the key check.** Take a published protocol, any hash function and the indexer's keys (`HolographicProtocol.generateKeys`). The index key of each batch layout and both commit keys pass the key check (`HolographicProtocol.keyPasses`, `Encoding.keyPasses`). -/
theorem publishedKeysPass (files : AuxiliaryFiles) (name : Published) :
    let P := ((publishedProtocols files).protocol name).iop
    ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash, ∀ p,
      ∀ check ∈ [P.keyPasses p (keys.indexKey p),
          P.weights.keyPasses keys.commitKeys.weights,
          P.safeguard.keyPasses keys.commitKeys.safeguard],
        check.evaluate hash = true := by
  with_reducible_and_instances exact @Bridged.publishedKeysPass _ files name

/-! **The claims aren't empty.** Each protocol claim (`ProtocolClaim`) has a declared length, and its proof bound has at least $2^{13}$ batches and one link proof. Each list in `Published.together` has a protocol, and no more link proofs than the proof bounds of its protocols. -/
theorem publishedClaimsAreNotEmpty :
    (∀ name : Published, name.claim.lengths ≠ [] ∧
      2 ^ 13 ≤ name.claim.bound.batches ∧ 1 ≤ name.claim.bound.links) ∧
    ∀ names links, (names, links) ∈ Published.together →
      names ≠ [] ∧ ∀ name ∈ names, links ≤ name.claim.bound.links := by
  with_reducible_and_instances exact @Bridged.publishedClaimsAreNotEmpty _

end Statements
