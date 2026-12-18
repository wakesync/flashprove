-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Core
import Statements.StoredCalls
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Verifier decisions on client records.** At a length variant of separated parameters, the _verifier decision_ on a client record is positive if and only if the client record has a request to prove, and the verifier decision of the full request check with BLAKE2b (`KeyedIOP.answer`) on this request, under the published separators, is positive. -/
def ClientBatch.answer (B : ClientBatch) (pp : SeparatedParameters K T)
    (i : ℕ) : List Bool :=
  B.records.map fun r => (B.request r).any fun x =>
    pp.published.translated.answer i B.batchLayout B.commitment
      B.proof [x] = [true]

/-! **Matching verifier options.** Verifier options _match_ a length variant of separated parameters if the following holds. If they give a printed class definition, its fingerprint (`fingerprint`) is the published class label of the length variant (`DomainSeparators`). -/
def CallOptions.Fit (o : CallOptions) (pp : SeparatedParameters K T)
    (i : ℕ) : Prop :=
  ∀ text ∈ o.printedSpec,
    fingerprint text.toUTF8.toList = pp.published.separators.specDigest i

/-! **Caching verifiers.** A _caching verifier_, for a validity checker $K$ (`ValidityChecker`), consists of the following functions, its _entry points_. A _cache file_ is a byte string. An entry point that writes a cache file may refuse, and most entry points take verifier options (`CallOptions`).

Two entry points take a verifier description and the number of a length variant. The first also takes the class definition and data files of a model class and the source code of protocol parameters, and writes a cache file, the _description cache_. The second also takes a description cache, and writes a cache file, the _key cache_.
Four entry points take a cache file.

- The first also takes a digest for the weights and a proof-string tuple (`ProofStrings`), and writes a cache file, a commitment cache (`CachingVerifier.IsCommitmentCache`).
- The second also takes the digest and the strings of one commitment (`SecretStrings`), and writes a _cache entry_ for one secret.
- The third also takes both digests and a cache entry for each secret, and joins them to a commitment cache.
- The fourth extracts a _per-secret string_ from the cache file for each secret.
One entry point splits a cache file into a _shared cache file_ and a _per-variant cache file_. Another takes both digests, and joins a per-variant cache file and a commitment cache to one cache file.
Three entry points return a list of decisions, positive or negative, on a client's batch (`ClientBatch`): one on the verifier description, one on key caches and one on commitment caches. Two entry points accept or reject a commit string for a digest of one secret: one on a key cache, and one on a per-variant and a shared cache file. Each cache file comes with a further string, its _supplied hash_.
One entry point maps a client's batch and a list of decisions to an _exit code_, and one maps the exit codes of several batches to a _combined exit code_. -/
structure CachingVerifier (K : ValidityChecker) where
  cacheDescription : K.VerifierDescription → (variant : ℕ) →
    KL.Dsl.Files → (parameters : String) → Option Bytes
  cacheKeys : K.VerifierDescription → (variant : ℕ) →
    (first : Bytes) → Option Bytes
  cacheCommitments : CallOptions → (file : Bytes) →
    Commitment → ProofStrings → Option Bytes
  cacheOneCommitment : CallOptions → (file : Bytes) → (ofSafeguard : Bool) →
    Commitment → SecretStrings → Option Bytes
  joinEntries : CallOptions → (file : Bytes) → (C C' : Commitment) →
    (entry : (ofSafeguard : Bool) → Bytes) → Option Bytes
  read : (file : Bytes) → (ofSafeguard : Bool) → Bytes
  split : (file : Bytes) → Option (Bytes × Bytes)
  joinParts : CallOptions → (own second : Bytes) →
    (C C' : Commitment) → Option Bytes
  onDescription : (logging : Bool) → K.VerifierDescription →
    (variant : ℕ) → ClientBatch → List Bool
  (onKeyCache onCommitmentCache : CallOptions → (hash file : Bytes) →
    ClientBatch → List Bool)
  commitOnKeyCache : CallOptions → (hash file : Bytes) →
    (ofSafeguard : Bool) → Commitment → Bytes → Bool
  commitOnParts : CallOptions → (hash own hash' common : Bytes) →
    (ofSafeguard : Bool) → Commitment → Bytes → Bool
  exitCode : ClientBatch → (answers : List Bool) → UInt32
  combinedCode : List UInt32 → UInt32

/-! **Commitment caches.** Take a caching verifier, a cache file $f$, a digest for the weights and a proof-string tuple, which includes the digest for the safeguard. A cache file is a _commitment cache_ of $f$ for these in two cases, under any verifier options.

- It is written from $f$, the digest and the proof-string tuple by the first entry point for commitments.
- It is joined on $f$ from a cache entry for each secret. This entry is written from the digest and the strings of the secret's commitment and from any cache file $f'$, such that the per-secret strings of $f$ and $f'$ for this secret don't collide (`CachingVerifier.Gives`). -/
def CachingVerifier.IsCommitmentCache (S : CachingVerifier K) (file : Bytes)
    (C : Commitment) (π : ProofStrings) (second : Bytes) : Prop :=
  let C' := π.safeguardCommitment
  (∃ o, second ∈ S.cacheCommitments o file C π) ∨
  ∃ o entry, second ∈ S.joinEntries o file C C' entry ∧
    ∀ g, ∃ o other, Set.InjOn concreteHash {S.read file g, S.read other g} ∧
      entry g ∈ S.cacheOneCommitment o other g (bif g then C' else C)
        (bif g then π.safeguard else π.weights)

/-! **Joinable cache files.** Two cache files are _joinable_ for a cache file $f$ if the following holds. The first is the per-variant cache file of $f$, and the second is the shared cache file of some cache file. No two among the prefixes of the second and of the shared cache file of $f$ collide (`CachingVerifier.Gives`). -/
def CachingVerifier.Parts (S : CachingVerifier K)
    (file own common : Bytes) : Prop :=
  ∃ common₀ other own', (common₀, own) ∈ S.split file ∧
    (common, own') ∈ S.split other ∧
    Set.InjOn concreteHash {x | x <+: common₀ ∨ x <+: common}

/-! **Expected decisions at all entry points.** Take a caching verifier $S$ (`CachingVerifier`), separated parameters, the number $i$ of a length variant, verifier options (`CallOptions`), a client's batch $B$ (`ClientBatch`) and a list of _expected decisions_. A list of decisions is _as expected under a condition_ if it equals the expected decisions when the condition holds, and otherwise consists of as many negative decisions. $S$ _reproduces_ the expected decisions if the following conditions hold, where entry points that decide or accept get the given verifier options, and entry points that write cache files get any.
The decisions on the verifier description and $B$ are the expected decisions.
The remaining conditions are for every description cache for $i$, written from any class definition and data files of a model class and any source code of protocol parameters, and the key cache that is written from it. They use two terms.

- Two byte strings _collide_ if they differ and have the same concrete hash (`concreteHash`).
- An entry point _is faithful to_ a cache file $f$ under a condition if the following holds for each cache file $f'$ that doesn't collide with $f$. The decisions on the hash of $f$, the cache file $f'$ and $B$ are as expected under the condition that $f' = f$, the verifier options match (`CallOptions.Fit`) and the given condition holds.
The entry point on key caches is faithful to the key cache, under no further condition.
Take digests $C$ and $C'$. In the proof-string tuple of $B$, put $C'$ as the commitment to the safeguard, and any batch string and client string. The entry point on commitment caches is faithful to each of the following cache files, under the condition that $C$ and $C'$ are the digests in $B$.

- A commitment cache of the key cache, for $C$ and this tuple (`CachingVerifier.IsCommitmentCache`).
- For a per-variant and a shared cache file that are joinable for the key cache (`CachingVerifier.Parts`), the per-variant cache file joined under $C$ and $C'$ to a commitment cache of the shared cache file, for $C$ and this tuple.

On any hash and cache file, the decisions of this entry point don't depend on the strings of the two commitments in $B$.
An entry point _rejects_ a cache file if it is faithful to it under a false condition. Shared and per-variant cache files are meant where the split doesn't refuse.

- The entry point on key caches rejects the description cache and the shared cache file of the key cache.
- The entry point on commitment caches rejects all commitment caches of these two, the per-variant cache file of the key cache, and all cache entries.
Let a commit string be accepted for a digest of one secret, either under the hash of the key cache or under the hashes of two cache files that are joinable for it, on cache files that don't collide with the hashed ones. Then both of the following hold.

- The verifier options match.
- At each batch layout of length variant $i$, the commit string passes for the digest (`Encoding.passes`), with BLAKE2b and under the published separators and commit key. -/
def CachingVerifier.Gives (S : CachingVerifier K)
    (pp : SeparatedParameters K T) (i : ℕ) (o : CallOptions)
    (B : ClientBatch) (expected : List Bool) : Prop :=
  let d := pp.description
  let Right (Condition : Prop) (answers : List Bool) :=
    answers = expected.map fun yes : Bool => decide (Condition ∧ yes)
  S.onDescription o.logging d i B = expected ∧
  ∀ files text, ∀ first ∈ S.cacheDescription d i files text,
  ∀ cached ∈ S.cacheKeys d i first,
    let Apart (x y : Bytes) := Set.InjOn concreteHash {x, y}
    let ReadsBack (call : _ → _ → _ → _ → List Bool) written Condition :=
      ∀ file, Apart file written →
        Right (file = written ∧ o.Fit pp i ∧ Condition)
          (call o (concreteHash written) file B)
    ReadsBack S.onKeyCache cached True ∧
    (∀ C C' batch client second,
      let π := { B.proof with safeguardCommitment := C', batch, slotString := client }
      (S.IsCommitmentCache cached C π second ∨ ∃ o' own common held,
        S.Parts cached own common ∧ S.IsCommitmentCache common C π held ∧
        second ∈ S.joinParts o' own held C C') →
      ReadsBack S.onCommitmentCache second
        ((C, C') = (B.commitment, B.proof.safeguardCommitment))) ∧
    (∀ hash file weights safeguard, S.onCommitmentCache o hash file B =
      S.onCommitmentCache o hash file
        { B with proof := { B.proof with weights, safeguard } }) ∧
    ((∀ file, file = first ∨
          file ∈ (S.split cached).map (fun (common, _) => common) →
        ReadsBack S.onKeyCache file False ∧ ∀ C π second,
          S.IsCommitmentCache file C π second →
              ReadsBack S.onCommitmentCache second False) ∧
      ∀ file, (file ∈ (S.split cached).map (fun (_, own) => own) ∨
          ∃ o' other g C own, file ∈ S.cacheOneCommitment o' other g C own) →
        ReadsBack S.onCommitmentCache file False) ∧
    ∀ g C string file file', (Apart file cached ∧
          S.commitOnKeyCache o (concreteHash cached) file g C string ∨
        ∃ own common, S.Parts cached own common ∧
          Apart file own ∧ Apart file' common ∧
          S.commitOnParts o (concreteHash own) file
            (concreteHash common) file' g C string) →
      let I := pp.published.translated
      o.Fit pp i ∧ ∀ p, I.iop.indexOf p = i →
        let passes {Secret} (E : Encoding Secret) :=
          (E.passes g I.iop.drawString C
            (I.commitKey p g, string)).evaluate blake2bHash
        if g then passes I.iop.safeguard else passes I.iop.weights

end Statements
