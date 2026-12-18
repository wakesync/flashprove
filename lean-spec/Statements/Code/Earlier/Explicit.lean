-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Common
import Statements.Fixed
import Statements.Code.Earlier.OneArgument
import Statements.Code.Earlier.PlainCompiler
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The relation of model classes.** The _relation of model classes_ is the following indexed relation (`IndexedRelation`). Its model classes are parsed class definitions whose data files are written out (`KL.Eval.resolve`).

- Models are members as in `KL.Eval.IsMember`.
- A constraint set is a member if the class definition has exactly one constraint block, and the set is a member of it (`KL.Eval.ConstraintSet.IsMember`).
- A request with safeguard bits (`Request`) is valid as in `KL.Eval.IsValid`. -/
abbrev classRelation : IndexedRelation where
  Spec := KL.Dsl.Spec
  Model := KL.Eval.LanguageModel
  Constraints := KL.Eval.ConstraintSet
  Request := Request
  IsModel := KL.Eval.IsMember
  AreConstraints s B := ∃ block, s.blocks = [block] ∧ B.IsMember s block
  IsValid s M B r := KL.Eval.IsValid s M B r.toRequest r.bits

/-! **Protocol claims.** A _protocol claim_ consists of the following.

- A parsed class definition (`KL.Dsl.Spec`) and its _file contents_, a list of named class expressions that stand for its data files. The _model class_ of the claim is the class definition with the file contents written out (`KL.Eval.resolve`).
- A list of _declared lengths_ of requests, and a proof bound (`ProofBound`).
- Two _commitment numbers_. Protocols with the same number for the weights, or for the safeguard, are meant for one commitment to this secret. -/
structure ProtocolClaim where
  definition : KL.Dsl.Spec
  contents : List (String × KL.Dsl.Value)
  lengths : List ℕ
  bound : ProofBound
  commitments : ForBoth ℕ
def ProtocolClaim.spec (claim : ProtocolClaim) : KL.Dsl.Spec :=
  KL.Eval.resolve claim.definition claim.contents

/-! **Explicit verifiers.** An _explicit verifier_ takes an option for logging, the number of a length variant, bytes for a batch layout or none, an index key (`IndexKey`), a digest for the weights, a proof-string tuple (`ProofStrings`), and requests to prove (`ProofRequest`), each with a client string and an opening (`HolographicProtocol.readOpening`). It returns a list of decisions. -/
abbrev ExplicitVerifier : Type :=
  (logging : Bool) → (variant : ℕ) → (batchLayout : Option Bytes) →
    IndexKey → Commitment → ProofStrings →
    List (ProofRequest × Bytes × Bytes) → List Bool

/-! **Explicit protocols.** An _explicit protocol_, or _protocol_, for a protocol claim (`ProtocolClaim`) consists of the following.

- An IOP (`HolographicProtocol`).
- Maps from its weights to models and from its safeguards to constraint sets.
- A set of honest provers with joined random tapes (`JoiningProvers`), the _specified provers_. -/
structure ExplicitProtocol (claim : ProtocolClaim) where
  iop : HolographicProtocol
  model : iop.Weights → KL.Eval.LanguageModel
  constraints : iop.Safeguard → KL.Eval.ConstraintSet
  provers : Set (JoiningProvers iop)

variable {claim : ProtocolClaim}

/-! **The argument of a protocol.** Its _argument_ is the compiled IOP (`HolographicProtocol.compile`) for the model class of its claim in the relation of model classes (`classRelation`), with the encoding of requests (`encode`). -/
def ExplicitProtocol.argument (P : ExplicitProtocol claim) :
    PreprocessingArgument classRelation :=
  P.iop.compile claim.spec P.model P.constraints (encode claim.spec)

/-! **Specified providers.** The _specified providers_ are the providers (`HolographicProtocol.provider`) of the specified provers. -/
def ExplicitProtocol.providers (P : ExplicitProtocol claim) :
    Set P.argument.Provider :=
  {provider | ∃ x ∈ P.provers, provider = P.iop.provider x.provers x.join}

/-! **Valid requests to prove.** A request to prove is _valid_ for secrets of the IOP if it is the encoding (`encode`) of a request that is valid for their model and constraints (`classRelation`). -/
def ExplicitProtocol.IsValid (P : ExplicitProtocol claim) (x : P.iop.Secrets)
    (r : ProofRequest) : Prop :=
  ∃ y, encode claim.spec y = r ∧ classRelation.IsValid claim.spec
    (P.model x.weights) (P.constraints x.safeguard) y

/-! **Batches that conform to batch shapes.** The batches of a protocol _conform to batch shapes_ (`BatchShapes`) if the following holds. A request to prove is well formed for the IOP (`ClaimInterface`) exactly if it is well formed up to the length bound of some length variant (`ProofRequest.WellFormed`, `BatchShapes.longest`).
Each batch layout of the IOP belongs to a length variant and corresponds to a batch layout (`BatchLayout`) for the batch shape of its length variant, whose bytes (`BatchLayout.bytes`) are its second byte string. All batch layouts for these batch shapes occur.
The number of slots is that of the batch shape. A list of requests can form a batch if and only if both of the following hold: the corresponding batch layout admits it, and each of its requests that is well formed for the IOP is also well formed up to the length bound of the length variant (`BatchShapes.longest`).
Each length variant has slots for clients. It also has a batch layout that admits every list of requests of the following form. It has no more requests than there are slots for clients, each request at the start of a slot track is well formed up to the length bound, and all other requests have empty outputs. -/
def ExplicitProtocol.FormsBatches (protocol : ExplicitProtocol claim)
    (par : BatchShapes) : Prop :=
  let P := protocol.iop
  let Fits (r : ClientRequest) :=
    ProofRequest.WellFormed ⟨r.prompt, r.output, 0, 0⟩ claim.spec
  (∀ r : ProofRequest, P.WellFormed (0 :: r.prompt) r.output ↔
    ∃ i < par.variants, r.WellFormed claim.spec (par.longest i)) ∧
  (∃ place : ∀ p : P.BatchLayout, BatchLayout (par.shape (P.indexOf p)),
    (∀ i < par.variants, ∀ q : BatchLayout (par.shape i),
      ∃ p, P.indexOf p = i ∧ (place p).start = q.start) ∧
    (∀ p, P.indexOf p < par.variants ∧
      ∃ label, P.describe p = (label, (place p).bytes)) ∧
    ∀ p : P.BatchLayout, let i := P.indexOf p
      P.maxBatchSize p = (par.shape i).slots ∧
      ∀ requests, P.Admitted p requests ↔ (place p).Admits requests ∧
        ∀ r ∈ requests, P.WellFormed (0 :: r.prompt) r.output →
          Fits r (par.longest i)) ∧
  ∀ i < par.variants, let B := par.shape i
    0 < B.usableSlots ∧ ∃ q : BatchLayout B, ∀ requests : List ClientRequest,
      requests.length ≤ B.usableSlots →
      (∀ k, ∀ r ∈ requests[k]?, if B.track ∣ k
        then Fits r (par.longest i) else r.output = []) →
      q.Admits requests

/-! **The soundness error for one proof.** The _soundness error for one proof_ at $n$ hash queries by a cheating prover is
$$\varepsilon(n) = \frac{n}{2^{128}} + \frac{47}{2^{125}} + \frac{24 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}}, \qquad m = n + 2^{55}.$$ -/
def soundnessErrorForOne (n : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 55 : ℕ)
  n / 2 ^ 128 + 47 / 2 ^ 125 +
    24 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **Extractors on digests.** Let $\mathcal E$ and $\mathcal E'$ map a digest and a query log to a model, or to a constraint set, or to nothing. The _extractors on digests_ are the extractors (`PreprocessingArgument.Extractor`) for the argument of a protocol (`ExplicitProtocol.argument`) that apply these maps to the digest in a commitment. -/
def ExplicitProtocol.extractor {claim} (P : ExplicitProtocol claim)
    (E : Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) :
    P.argument.Extractor :=
  ⟨fun (C, _) => E C, fun (C', _) => E' C'⟩

/-! **Weights that represent a model.** Weights $w$ of a protocol _represent_ a model $M$ if the following holds for the model $M'$ of $w$.

- If $M$ isn't in bf16 (bfloat16), then $M'$ has the written form of $M$ (`KL.Eval.Network.written`).
- The model behaviors of $M$ and $M'$ are equivalent (`KL.Eval.Run.Equivalent`).
- For each constraint set $B$ that is a member (`classRelation`), there is a safeguard such that the same requests are valid for $M$ with $B$ and for $M'$ with the constraint set of this safeguard. -/
def ExplicitProtocol.Represents {claim} (P : ExplicitProtocol claim)
    (w : P.iop.Weights) (M : KL.Eval.LanguageModel) : Prop :=
  let s := claim.spec
  let M' := P.model w
  let written : KL.Eval.LanguageModel → KL.Dsl.Model := fun
    | .transformer N | .hybrid N | .general N | .bf16 N => N.written
  ((written M).scheme ≠ .bf16 → written M' = written M) ∧
  (KL.Eval.eval s M).Equivalent (KL.Eval.eval s M') ∧
  ∀ B, classRelation.AreConstraints s B → ∃ g,
    classRelation.IsValid s M B = classRelation.IsValid s M' (P.constraints g)

/-! **Binding to values.** Let a commitment be computed from a secret and randomness, and let each secret have a value. The commitment is _binding to values with_ an extractor $\mathcal E$ and error $\varepsilon$ if the following holds.
Let $\mathcal C$ be a committer that makes at most $n$ hash queries and returns a commitment $C$ and an opener, which makes at most $n'$ hash queries and returns a secret and randomness.
First $\mathcal C$ runs, with query log $Q$, and then the opener. With probability at most $\varepsilon(n + n')$, the commitment to its secret with its randomness is $C$, and $\mathcal E(C, Q)$ isn't the value of the secret. -/
def BindsTo {Secret Randomness Value : Type}
    (commit : Secret → Randomness → DeterministicAlgorithm Commitment)
    (value : Secret → Value)
    (extractor : Commitment → Trace → Option Value)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (committer :
      Bounded n (Commitment × Bounded n' (Secret × Randomness))),
    Prob (do
        let ((C, opener), Q) ← committer.val.withTrace
        let (secret, randomness) ← opener.val
        let recomputed ← (commit secret randomness).toRandomized
        pure (recomputed = C ∧ extractor C Q ≠ some (value secret)))
      {won | won} ≤ ε (n + n')

/-! **Zero knowledge with the errors of batch provers.** Take a statement on a number of proving steps and an error, and a number of link proofs. The statement holds _with the errors of batch provers_ if it holds in the following cases, where the error is $1$ above $2^{64}$ hash queries.

- For $t$ proving steps (`StepCount`), the error is the error with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
- If there is no link proof, for $2^{15}$ proving steps the error is $2^{-146}$. -/
def WithBatchErrors (Holds : (steps : ℕ) → (ℕ → ℕ → ℝ≥0∞) → Prop)
    (links : ℕ) : Prop :=
  let error (ε : ℝ≥0∞) (n _ : ℕ) := if n ≤ 2 ^ 64 then ε else 1
  (∀ t : StepCount, Holds t (error (renewalError t + 5 * t ^ 2 / 2 ^ 183))) ∧
  (links = 0 → Holds (2 ^ 15) (error (1 / 2 ^ 146)))

end Statements
