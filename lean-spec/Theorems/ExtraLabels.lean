-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.LabelsApart
import Proofs.Extra.LabelChecks
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **A digest fixes its commit-key label.** Take a hash function, a digest $C$, and two encodings $S$ and $S'$ (`Encoding`), each with a byte string as header. For each encoding, let a verifier for commit proofs or link proofs accept $C$ with its header, for some key, proof and algorithm that draws the random string (`Encoding.verify`).

Let $x$ be the string with tag $7$ (`tagged`) that consists of the commit-key label of $S$ and bytes $3$ to $34$ of its header, and let $x'$ be the same for $S'$. Then the commit-key labels of $S$ and $S'$ are equal, or $x$ and $x'$ are different and have the same hash. -/
theorem digestFixesLabel {Secret Secret' : Type} (S : Encoding Secret)
    (S' : Encoding Secret') (hash : Hash) (C : Commitment)
    (head head' : Bytes)
    (passes : ∃ ofSafeguard linking draw key π,
      (S.verify ofSafeguard linking draw key (C, head) π).evaluate hash)
    (passes' : ∃ ofSafeguard linking draw key π,
      (S'.verify ofSafeguard linking draw key (C, head') π).evaluate hash) :
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash := by
  with_reducible_and_instances exact @Proved.digestFixesLabel Secret Secret' S S' hash C head head' passes passes'

/-! **Without a collision, domain separators fix the verifiers.** Take two choices of separated parameters (`SeparatedParameters`), with IOPs $\Pi$ and $\Pi'$, and numbers $i$ and $i'$ of length variants.
The check of the domain separators of the first parameters for $i$ (`Translator`) makes at most $138$ hash queries.

Take an encoding of $\Pi$, a secret, a random string $\Sigma$ and randomness $r$ for the encoder. There is randomness $r'$ such that, for all random strings $\Sigma'$ and all salts, committing with $\Sigma$ and $r$ is the same algorithm as committing with $\Sigma'$ and $r'$ (`Encoding.commit`).
The rest holds for every hash function at which the separators pass without a collision for $i$ and $i'$ (`PassWithoutCollision`).
Both proof labels of $\Pi$ have $192$ bytes. The batch label of each batch layout of $i$ has $128$ bytes.
Take the encodings of $\Pi$ and $\Pi'$ for the weights, or those for the safeguard. If they have the same commit-key label and the same proof label, then they have the same algorithms that make and check the commit key (`Encoding.indexer`, `Encoding.keyPasses`), and the same verifiers for commit proofs and link proofs (`Encoding.verify`).
If the index of $\Pi$ at position $i$ and that of $\Pi'$ at position $i'$ (`HolographicProtocol`) have the same index label, then they are equal, and the random strings have the same names.

Let $I$ be the index of a commit IOP of $\Pi$. It equals every index of a commit IOP of $\Pi'$ that has the same index label, and its index label differs from that of the index of $\Pi'$ at position $i'$.
Let a batch layout of $i$ and one of $i'$ have the same two byte strings, and let $\Pi$ and $\Pi'$ have the same commit-key label for each secret. Then $i$ and $i'$ have the same batch shape, and the two batch layouts have the same key check for the index key (`HolographicProtocol.keyPasses`) and the same verifier of requests (`HolographicProtocol.verifyRequest`). -/
theorem separatorsFixVerifiers
    (pp pp' : SeparatedParameters validityChecker.core translator.core)
    (i i' : ℕ) :
    let P := pp.iop
    let P' := pp'.iop
    (translator.core.checkSeparators pp.description pp.separators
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
        P.verifyRequest p = P'.verifyRequest p' := by
  with_reducible_and_instances exact @Proved.separatorsFixVerifiers pp pp' i i'

end Statements
