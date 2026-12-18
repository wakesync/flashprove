-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.MasterService
import Proofs.Earlier.Compiled
import Proofs.Earlier.Masters
import Proofs.Earlier.Together
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Releasing a master matrix.** To _release_ a master matrix by an equality prover description (`SameWeightsProverDescription`) with arrays $\sigma$ under domain separators, the provider draws a tape $\rho'$ and a table of salts. It computes the release (`Encoding.commitOutput`) with the committer of the matrix's commit program (`CommitmentFormat.committer`), in which the matrix has no condition, whose tables are $\sigma$ with the matrix as array $5$, and with the empty list for the random string. It keeps $\rho'$. -/
def SameWeightsProverDescription.release
    {verifierDescription : ParsedVerifierDescription}
    {proverDescription : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription verifierDescription
      proverDescription) (x : DomainSeparators)
    (matrix : E.sameWeights.reference.Secret) (σ : Arrays Scalar) :
    RandomizedAlgorithm (CommitOutput × RandomTape) := do
  let S := E.sameWeights.format
  let offline := oneTimeProgramOf E.sameWeights.joint E.joint
    true false (verifierDescription.IsWeights, ⊤)
  let ρ' ← RandomTape.sample offline.lines offline.cells
  let salts ← drawSalts 32
  let M := arrayOf matrix
  let committer := S.committer false offline (fun _ => M)
    (fun _ => Function.update σ 5 M) ρ'
  let release ← withWorkFallback
    ((E.sameWeights.iop.under x).safeguard.commitOutput true false []
      ⟨matrix, trivial⟩ { committer with } salts salts)
  pure (release, ρ')

/-! **Making an equality proof.** Let an equality prover description (`SameWeightsProverDescription`), weights, a master matrix and arrays for each random string be given, and for both the weights and the master matrix a release with its tape. The provider draws a further tape and a table of salts, and proves a batch of the equality protocol on both releases (`HolographicProtocol.proveBatch`, `SameWeightsProverDescription.onlineProver`). The equality proof (`EqualityProof`) has the prompt and output of the prover description, and the proof strings of both releases, of the batch and of the client of slot $0$. It also has the opening of this slot. -/
def SameWeightsProverDescription.prove
    {verifierDescription : ParsedVerifierDescription}
    {proverDescription : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription verifierDescription
      proverDescription)
    (weights : verifierDescription.iop.Weights)
    (matrix : List ℕ → Scalar) (σ : List Bytes → Arrays Scalar)
    (own master : CommitOutput × RandomTape) :
    RandomizedAlgorithm EqualityProof := do
  let online := batchProgramOf E.sameWeights.joint E.joint
  let τ ← RandomTape.sample online.lines online.cells
  let salts ← drawSalts 40
  let releases := (own.1, master.1)
  let (batch, readers) ← withWorkFallback
      (E.sameWeights.iop.proveBatch () {} releases
    [E.text] (E.onlineProver weights matrix σ own.2 master.2 τ) salts)
  pure ⟨E.text.1, E.text.2,
    { publishedStrings none releases with
      batch, slotString := (readers 0).1 },
    [(readers 0).2]⟩

/-! **Making an equality proof under separators.** This is the same under domain separators (`HolographicProtocol.under`). -/
def SameWeightsProverDescription.proveUnder
    {V : ParsedVerifierDescription} {data : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription V data) (x : DomainSeparators)
    (weights : V.iop.Weights)
    (matrix : List ℕ → Scalar) (σ : List Bytes → Arrays Scalar)
    (own master : CommitOutput × RandomTape) :
    RandomizedAlgorithm EqualityProof := do
  let online := batchProgramOf E.sameWeights.joint E.joint
  let τ ← RandomTape.sample online.lines online.cells
  let salts ← drawSalts 40
  let releases := (own.1, master.1)
  let (batch, readers) ← withWorkFallback
    ((E.sameWeights.iop.under x).proveBatch () {} releases
      [E.text] (E.onlineProver weights matrix σ own.2 master.2 τ) salts)
  pure ⟨E.text.1, E.text.2,
    { publishedStrings none releases with
      batch, slotString := (readers 0).1 },
    [(readers 0).2]⟩

/-! **Ties: equality proofs between setups and masters.** A _setup_ has at least a verifier description and a prover description for its length variant $0$. Let $n$ setups be given.
_Ties_ of these to masters consist of a number of _masters_ and a number of ties. A tie joins one master to the weights of one setup, and has an equality prover description (`SameWeightsProverDescription`), the domain separators of the setup, and three of its own.
One of the ties of each master is its _maker_. -/
structure Ties {n : ℕ} (verifierDescription : Fin n → ParsedVerifierDescription)
    (proverDescription : Fin n → KL.Klv.Scrolls) where
  (masters count : ℕ)
  masterOf : Fin count → Fin masters
  setupOf : Fin count → Fin n
  tie : ∀ e, SameWeightsProverDescription (verifierDescription (setupOf e))
    (proverDescription (setupOf e))
  labels : Fin count → DomainSeparators × Bytes × Bytes × Bytes
  maker : Fin masters → Fin count
  makes : ∀ j, masterOf (maker j) = j

/-! **The separators of a tie.** They join those of the setup and its own (`DomainSeparators.withReference`). -/
abbrev Ties.separators {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription) (e : Fin X.count) :=
  (X.labels e).1.withReference (X.labels e).2

/-! **Consistent ties.** Ties are _consistent_ if the joint verifier descriptions (`SameWeightsVerifierDescription.joint`) of all ties of a master list the same data for the master matrix. These are its sizes, codes, labels, public arrays and one-time proofs, and the kinds of matrices that these proofs draw (`drawnKinds`). They also have the same two labels for it. -/
def Ties.Consistent {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription) : Prop :=
  let T e := (X.tie e).sameWeights.joint.schedules
  let part e := (T e).guard
  let kinds e := drawnKinds (T e).kinds (oneTimeScripts (part e))
  ∀ e e', X.masterOf e = X.masterOf e' →
    part e = part e' ∧ kinds e = kinds e' ∧
      (X.labels e).2.1 = (X.labels e').2.1 ∧
      (X.labels e).2.2.1 = (X.labels e').2.2.1

/-! **The symbols that ties open.** A tie (`Ties`) _opens_ as many symbols as a batch of its joint verifier description (`batchOpens`, `SameWeightsVerifierDescription.joint`). The ties of a setup open the sum. -/
def Ties.opens {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription) (i : Fin n) :
    ℕ :=
  ∑ e with X.setupOf e = i,
    batchOpens (X.tie e).sameWeights.joint.schedules

/-! **Ties that fit.** Ties _fit_ beside a set of byte strings if there are at most $32$ ties and the following conditions hold.
Take the batch label of any tie, and any string of the set. Neither is a prefix of the other.
Let the maker of a master open $s_0$ symbols, and let a copy suffice for $N$ batches (`batchesPerCopy`) under the maker's joint verifier description and prover description. The ties of the master open at most $s_0 N$ symbols in all. -/
def Ties.Fit {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription)
    (others : Set Bytes) : Prop :=
  let T e := (X.tie e).sameWeights.joint.schedules
  X.count ≤ 32 ∧
  (∀ e, ∀ other ∈ others,
    ¬ (X.labels e).2.2.2 <+: other ∧ ¬ other <+: (X.labels e).2.2.2) ∧
  ∀ j, ∑ e with X.masterOf e = j, batchOpens (T e) ≤
    batchOpens (T (X.maker j)) *
      batchesPerCopy (T (X.maker j)) (X.tie (X.maker j)).joint

/-! **The master matrices of ties.** Let ties (`Ties`) be given, with weights for each setup. _Master matrices_ for these consist of a matrix in its maker's master format (`ReferenceFormat`) for each master. At every tie, the master matrix matches the weights (`SameWeightsVerifierDescription.Matches`). They come with any arrays (`Arrays`) for each master, and for each tie and random string. -/
structure Ties.Matrices {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription)
    (own : ∀ i, (verifierDescription i).iop.Weights) where
  master : ∀ j, (X.tie (X.maker j)).sameWeights.reference.Secret
  tied : ∀ e, (X.tie e).sameWeights.Matches (own (X.setupOf e))
    (arrayOf (master (X.masterOf e)))
  masterArrays : Fin X.masters → Arrays Scalar
  tieArrays : Fin X.count → List Bytes → Arrays Scalar

/-! **What ties publish.** Ties publish a commitment for each master and an equality proof (`EqualityProof`) for each tie. -/
abbrev Ties.Published {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription) :=
  (Fin X.masters → Commitment) × (Fin X.count → EqualityProof)

/-! **Proving ties.** Let each setup also have a release of its weights, with its tape. To _prove_ the ties, the provider releases each master matrix by the prover description of its maker (`SameWeightsProverDescription.release`), and makes an equality proof for each tie (`SameWeightsProverDescription.proveUnder`), each with its arrays. The releases are run as they are, unless another way to run them is given. -/
def Ties.prove {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription)
    {own} (M : X.Matrices own) (kept : Fin n → CommitOutput × RandomTape)
    (run : Fin X.masters → RandomizedAlgorithm (CommitOutput × RandomTape) →
      RandomizedAlgorithm (CommitOutput × RandomTape) := fun _ A => A) :
    RandomizedAlgorithm X.Published := do
  let masters ← inOrder fun j => run j <|
    (X.tie (X.maker j)).release (X.separators (X.maker j))
      (M.master j) (M.masterArrays j)
  let proofs ← inOrder fun e =>
    (X.tie e).proveUnder (X.separators e) (own _)
      (arrayOf (M.master (X.masterOf e)))
      (M.tieArrays e) (kept (X.setupOf e)) (masters (X.masterOf e))
  pure (fun j => (masters j).1.commitment, proofs)

/-! **The commitment to either secret.** A service publishes its commitment to the weights, and proof strings that name its commitment to the safeguard. -/
def commitmentIn (published : Commitment × ProofStrings)
    (ofSafeguard : Bool) : Commitment :=
  if ofSafeguard then published.2.safeguardCommitment else published.1

/-! **Ties that pass.** Let ties be given (`Ties`), and let each of their setups have a commitment to its weights. What the ties have published _passes_ under a hash function if the equality proof of each tie passes (`HolographicProtocol.checkEquality`) for its master's commitment and its setup's commitment. -/
def Ties.Pass {n verifierDescription proverDescription}
    (X : @Ties n verifierDescription proverDescription) (hash : Hash)
    (own : Fin n → Commitment) (published : X.Published) :
    Prop :=
  ∀ e, (((X.tie e).sameWeights.iop.under (X.separators e)).checkEquality ()
    (published.1 (X.masterOf e)) (own (X.setupOf e))
    (published.2 e)).evaluate hash = true

/-! **Publishing a result.** A service (`Service`) that _publishes the result_ of an algorithm runs this on its state at the end of its start. -/
def Service.publishing {I : Interface} {X : Type} (Z : Service I)
    (more : Z.State → RandomizedAlgorithm X) : Service (I.also X) :=
  { Z with
    start := do
      let (commitment, published, state) ← Z.start
      pure (commitment, (published, ← more state), state) }

end Statements
