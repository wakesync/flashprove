-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Published
import Statements.Surface.Labels
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Key strings.** Let $\mathsf{ik}, \mathsf{ck}, \mathsf{ck}'$ be index keys (`IndexKey`) with index commitments $\gamma, \gamma_1, \gamma_2$, and $\mathsf{tag}$ the key tag (`IndexKey.tagBytes`). Their _key string_ is the concatenation
$$\mathsf{ks}(\mathsf{ik}, \mathsf{ck}, \mathsf{ck}') = \gamma \,\|\, \mathsf{tag}(\mathsf{ck}) \,\|\, \gamma_1 \,\|\, \mathsf{tag}(\mathsf{ck}') \,\|\, \gamma_2.$$
Let $\mathcal V$ be an explicit verifier (`ExplicitVerifier`), $i \in \mathbb N$ the number of a length variant, and $\mathsf{rd}$ a map from byte strings to triples of index keys. The map $\mathsf{rd}$ _reads key strings_ for $\mathcal V$ at $i$ if the following holds on all inputs of $\mathcal V$ with this $i$. Let $\mathsf{ik}$ be the index key among them, and $\mathsf{ck}, \mathsf{ck}'$ the commit keys for weights and safeguard in the proof-string tuple (`SecretStrings`). If $\mathcal V$ accepts some request or request by slot, then
$$\mathsf{rd}\big(\mathsf{ks}(\mathsf{ik}, \mathsf{ck}, \mathsf{ck}')\big) = (\mathsf{ik}, \mathsf{ck}, \mathsf{ck}').$$
On all other byte strings $\mathsf{rd}$ is arbitrary. -/
def keyString (key weightsKey safeguardKey : IndexKey) : Bytes :=
  let stamp (k : IndexKey) := k.tagBytes ++ k.commitment
  key.commitment ++ stamp weightsKey ++ stamp safeguardKey
def ReadsKeyStrings (V : ExplicitVerifier) (variant : ℕ)
    (read : Bytes → IndexKey × IndexKey × IndexKey) : Prop :=
  ∀ layout key C C' (shared : SharedProof) requests bySlot,
    let (decisions, opened) :=
      V variant layout key C C' shared requests bySlot
    true ∈ decisions ++ opened →
    let (first, second) := (shared.weights.key, shared.safeguard.key)
    read (keyString key first second) = (key, first, second)

/-! **The type of the Rust verifier.** An element of this type consists of three sets, one for each kind of call of the Rust verifier: the inputs on which the call ends with a yes. Let $i \in \mathbb{N}$ be the number of a length variant, $K$ a byte string with the keys, $C, C'$ commitments (`Commitment`) and $\Psi$ a proof-string tuple (`HolographicIOP.checkBatch`).

- A _batch call_ takes $(i, K, b, C, C', \Psi, (r_j, \sigma_j)_j)$, with bytes $b$ for a batch layout or $\bot$, requests to prove $r_j$ and slot proofs $\sigma_j$ as in `ExplicitVerifier`, and a list of requests by slot (`SlotRequest`).
- A _commit call_ takes $(i, K, f, C, \mathsf{cs})$, where $f$ is a role (`Role`) and $\mathsf{cs}$ is a commit string (`Encoding.checkProof`).
- A _same-weights call_ takes $K$, and $(C, C_0, r, \Psi, \sigma)$ as for same-weights verifiers ("The same-weights verifiers (Lean)" of STATEMENTS.html), with a commitment $C_0$ for the reference weights, a request to prove $r$ and a slot proof $\sigma$. -/
structure RustVerifier where
  batch : (variant : ℕ) → (keys : Bytes) → (batchLayout : Option Bytes) →
    (C C' : Commitment) → SharedProof → List (ProofRequest × SlotProof) →
    List SlotRequest → Prop
  commit : (variant : ℕ) → (keys : Bytes) → Role →
    Commitment → (commitString : Bytes) → Prop
  sameWeights : (keys : Bytes) → (C C₀ : Commitment) → ProofRequest →
    SharedProof → SlotProof → Prop

/-! **The type of the Lean verifier program.** The type has the following entries. Keys, digests, commit strings and _cache files_, which store programs that were written from the protocol and the results of earlier checks, are byte strings.

Sets of _input lines_ $\ell$ and of responses of a prover. A map $\mathsf{req}$ gives for $\ell$ a request to prove (`ProofRequest`) with a slot proof (`HolographicIOP.checkSlot`), or $\bot$. A map $\mathsf{line}$ gives an input line for a response and a client record (`KL.Entry.Own`).
Four predicates say which files count as cache files: a _key cache_ for the number of a length variant and keys; a _commitment cache_ for a key cache, two commitments (`Commitment`) and a proof-string tuple (`HolographicIOP.checkBatch`); a list of _commit caches_ for a key cache; and a _same-weights cache_ for keys.
The texts from which cache files are made: a verifier text (`VerifierText`) and a string, the _class text_, for the number of each length variant, and a verifier text for same-weights proofs.
Three calls take an option for logging. A _printed class definition_ is a string or $\bot$.

- A _batch call_ takes a bit that says whether it reads a commitment cache or a key cache, a printed class definition, a digest, a cache file, bytes for a batch layout or $\bot$, two commitments, a proof-string tuple, input lines and requests by slot (`SlotRequest`). It returns two lists of decisions.
- A _commit call_ takes a printed class definition, lists of digests and of cache files, a role (`Role`), a commitment and a commit string (`Encoding.checkProof`). It returns a decision.
- A _same-weights call_ takes a cache file, two commitments, a request to prove (`ProofRequest`), a proof-string tuple and a slot proof. It returns a decision.

The _exit code_ for client records, input lines, requests by slot and a list of decisions, and the _combined code_ for a list of exit codes. -/
structure VerifierProgram where
  (Line Response : Type)
  requestIn : Line → Option (ProofRequest × SlotProof)
  lineOf : Response → KL.Entry.Own → Line
  IsKeyCache : (variant : ℕ) → (keys file : Bytes) → Prop
  IsCommitmentCache : (keyCache : Bytes) → (C C' : Commitment) →
    SharedProof → (file : Bytes) → Prop
  AreCommitCaches : (keyCache : Bytes) → (files : List Bytes) → Prop
  IsSameWeightsCache : (keys file : Bytes) → Prop
  text : (variant : ℕ) → VerifierText
  sameWeightsText : VerifierText
  classText : (variant : ℕ) → String
  verify : (onCommitmentCache logging : Bool) →
    (printedClass : Option String) → (digest file : Bytes) →
    (batchLayout : Option Bytes) → (C C' : Commitment) → SharedProof →
    List Line → List SlotRequest → List Bool × List Bool
  commit : (logging : Bool) → (printedClass : Option String) →
    (digests files : List Bytes) → Role → Commitment →
    (commitString : Bytes) → Bool
  sameWeights : (logging : Bool) → (file : Bytes) → (C C₀ : Commitment) →
    ProofRequest → SharedProof → SlotProof → Bool
  exitCode : List KL.Entry.Own → List Line → List SlotRequest →
    (answers : List Bool) → UInt32
  combinedCode : List UInt32 → UInt32

end Statements.Surface
