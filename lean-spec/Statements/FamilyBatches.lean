-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Family
import Statements.Fixed
import Statements.JudgeRelation
import Statements.Slots
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {F : ProtocolFamily}

/-! **Parameters of a batch prover.** The _parameters of a batch prover_ are a separated protocol with a prover (`ProtocolFamily.SeparatedWithProver`) with a chosen proof bound (`ChosenProofBound`). The chosen proof bound has at most $2^{15}$ batches, and the proof bound of the prover file dominates it (`ProofBound.Covers`). -/
structure ProtocolFamily.ForBatches (F : ProtocolFamily)
    extends F.SeparatedWithProver where
  chosen : ChosenProofBound
  covered : bound.Covers chosen ∧ chosen.batches ≤ 2 ^ 15

/-! **Specified batch provers.** For a set of secrets, the _specified batch provers_ are the batch provers (`KeyedIOP.batchProver`) of the honest provers that belong to the prover file, for the valid requests of the model class on tensors (`SpecOnTensors.IsValid`) and the chosen proof bound. -/
def ProtocolFamily.ForBatches.batchProvers (pp : F.ForBatches)
    (secrets : Set pp.iop.Secrets) :=
  {Z | ∃ x ∈ pp.keyed.provers pp.prover secrets,
    Z = pp.keyed.batchProver pp.onTensors.IsValid x.provers pp.chosen
        secrets}

/-! **Batches that conform to the batch shapes.** The batches of a separated protocol _conform to the batch shapes_ of its length variants (`BatchShapes`) if the following holds. Each batch layout of the IOP corresponds to a batch layout (`BatchLayout`) for the batch shape of its length variant, and all batch layouts for these batch shapes occur. A batch layout of the IOP that is read off bytes corresponds to one with these bytes (`BatchLayout.bytes`).
The number of slots is that of the batch shape. A list of requests can form a batch if and only if both of the following hold: the corresponding batch layout admits it, and each of its requests that is well formed for the IOP is also well formed up to the length bound of the length variant (`BatchShapes.longest`).
Each length variant has slots for clients. It also has a batch layout that admits every list of requests of the following form. It has no more requests than there are slots for clients, each request at the start of a slot track is well formed up to the length bound, and all other requests have empty outputs. -/
def ProtocolFamily.Separated.FormsBatches (pp : F.Separated) : Prop :=
  let (s, par) := (pp.onTensors, pp.protocol.shapes)
  let P := pp.iop
  let Fits (r : ClientRequest) := s.WellFormed ⟨r.prompt, r.output, 0, 0⟩
  (∃ place : ∀ p : P.BatchLayout, BatchLayout (par.shape (P.indexOf p)),
    (∀ i < par.variants, ∀ q : BatchLayout (par.shape i),
      ∃ p, P.indexOf p = i ∧ (place p).start = q.start) ∧
    (∀ i bytes, ∀ p ∈ pp.keyed.batchLayout i (some bytes),
      (place p).bytes = bytes) ∧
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

/-! **The argument on tensors.** The _argument on tensors_ of a separated protocol (`ProtocolFamily.Separated`) is its compiled IOP (`KeyedIOP.compiled`) for the relation on tensors (`tensorRelation`). Its indexer uses the given domain separators without a check. -/
def ProtocolFamily.Separated.argument (pp : F.Separated) :
    PreprocessingArgument tensorRelation :=
  pp.protocol.toKeyed.compiled ⟨id, id, id⟩ pp.onTensors
    (pure (some pp.separators))

/-! **Specified providers on tensors.** For a prover file and a set of secrets, these are the providers (`KeyedIOP.provider`) of the honest provers that belong to the prover file (`KeyedIOP`). -/
def ProtocolFamily.Separated.providers (pp : F.Separated)
    (data : F.Prover) (secrets : Set pp.iop.Secrets) :
    Set pp.argument.Provider :=
  let I := pp.protocol.toKeyed
  {provider | ∃ x ∈ I.provers data secrets,
    provider = I.provider _ _ _ x.provers x.join secrets}

/-! **Passing safeguard bits.** The safeguard bits of a proof under any protocol (`ProtocolFamily.AnyProof`) _pass_ under a digest $C$ for the model if both of the following hold.

- The proof's domain separators pass for its length variant.
- The check without prompt and output (`HolographicProtocol.checkWithoutMessages`) decides yes for $C$ and the digest that the proof names, on the client's slot (`slotNumber`), the safeguard bits of the request and the opening. -/
def ProtocolFamily.AnyProof.bitsPass (C : Commitment) :
    F.AnyProof → DeterministicAlgorithm Bool
  | ⟨pp, r, proof, opening⟩ => do
    let separated ← pp.protocol.checkSeparators pp.separators
      (pp.iop.indexOf proof.layout)
    pure (separated && (← decides (pp.iop.checkWithoutMessages C
      proof.strings.safeguardCommitment
      ⟨slotNumber proof.strings.slotString, r.bits, opening⟩ proof)))

/-! **Proofs that certify a judge bit.** A proof under any protocol (`ProtocolFamily.AnyProof`) _certifies_ a bit for a token sequence under digests $D$ and $D'$ if the sequence has at least two tokens, the proof names $D'$, and the following holds.
If the judge model of the proof's model class can't read the sequence (`SpecOnTensors.Takes`), then the bit is $1$, the domain separators pass (`ProtocolFamily.Separated.separatorsPass`), and its proof-string tuple passes the check of published proof strings under $D$ and $D'$ (`HolographicProtocol.checkPublished`).
Otherwise the proof is accepted under $D$ (`ProtocolFamily.AnyProof.accepted`), its request is the judge request for the sequence and some safeguard bits (`SpecOnTensors.judgeRequest`), and the bit is the lowest of these. -/
def ProtocolFamily.AnyProof.showsBit (π : F.AnyProof) (D D' : Commitment)
    (text : List Token) (bit : Bool) : DeterministicAlgorithm Bool := do
  let ⟨pp, r, (_, _, strings), _⟩ := π
  unless 2 ≤ text.length ∧ strings.safeguardCommitment = D' do
    return false
  if ¬ pp.onTensors.Takes text then
    pure (bit && (← pp.separatorsPass) &&
      (← pp.iop.checkPublished (D, D') strings))
  else
    pure ((← π.accepted D) && r = pp.onTensors.judgeRequest text r.bits &&
      bit = r.bits.testBit 0)

/-! **Sharing rules.** A _sharing rule_ for a protocol family has two entries.

- A test on lists of protocols of the family, each with a prover file and a number of link proofs. It says which of them _may share_ a commitment to weights.
- For several protocols of the family, each with a prover file, and a set of joint secrets, a set of joint provers (`JointProvers`). -/
structure SharingRule (F : ProtocolFamily) where
  mayShare : List (F.Name × F.Prover × ℕ) → Bool
  jointProvers : ∀ {last : ℕ} (name : Fin (last + 1) → F.Name),
    let P i := (F.protocol (name i)).iop
    (Fin (last + 1) → F.Prover) →
      Set (∀ i, (P i).Secrets) → Set (JointProvers P)

variable {S : SharingRule F}

/-! **Co-committed batch provers.** One or more _co-committed batch provers_ have parameters (`ProtocolFamily.ForBatches`) whose protocols and prover files, with the chosen numbers of link proofs, may share a commitment to weights by a sharing rule (`SharingRule`). They have the same commit-key label for the weights (`Encoding`). -/
structure SharingRule.CoCommitted (S : SharingRule F) where
  last : ℕ
  member : Fin (last + 1) → F.ForBatches
  passes : S.mayShare (List.ofFn fun i => ((member i).name,
    (member i).prover, (member i).chosen.links))
  oneLabel : ∀ i, (member i).iop.weights.label = (member 0).iop.weights.label

/-! **The indexer of co-committed batch provers.** This indexer runs the indexers of their IOPs (`HolographicProtocol.generateKeys`) in turn (`allIndexers`). -/
def SharingRule.CoCommitted.index (z : S.CoCommitted) :
    DeterministicAlgorithm (Option (∀ i, (z.member i).iop.Keys)) :=
  allIndexers fun i => (z.member i).iop.generateKeys

/-! **The joint provers of co-committed batch provers.** The _specified joint provers_ are those that the sharing rule gives for their protocols, their prover files and a set of joint secrets (`SharingRule`), under the domain separators (`HonestProvers.under`). -/
def SharingRule.CoCommitted.provers (z : S.CoCommitted)
    (secrets : Set (∀ i, (z.member i).iop.Secrets)) :
    Set (JointProvers fun i => (z.member i).iop) :=
  {J | ∃ J₀ ∈ S.jointProvers (z.member · |>.name)
      (z.member · |>.prover) secrets,
    J = { J₀ with provers i := (J₀.provers i).under (z.member i).separators }}

/-! **The joint batch prover on a shared commitment.** This is the joint batch prover (`jointBatchProver`) of the keyed IOPs of co-committed batch provers, each with the valid requests of its model class on tensors (`SpecOnTensors.IsValid`) and its chosen proof bound. -/
abbrev SharingRule.CoCommitted.batchProver (z : S.CoCommitted) :=
  jointBatchProver (z.member · |>.keyed) 
    (z.member · |>.onTensors.IsValid) (z.member · |>.chosen)

/-! **The staggered batch prover on a shared commitment.** Joint provers $J$ of co-committed batch provers (`JointProvers`, `SharingRule.CoCommitted`) and a set of joint secrets give the following prover with a state (`StatefulProver`).

- An instance is either a _start step_, which is the number of a batch prover, or a proving step with such a number, as for the joint batch prover (`SharingRule.CoCommitted.batchProver`).
- A witness is a list of requests.
- A proof consists of the publication of this batch prover (`Publication`) and a step response (`StepAnswer`).

At its own start, it draws the shared randomness and publishes nothing. It starts a batch prover when an instance first names it, with the shared randomness (`HonestProvers.startBatchProver`), and keeps the result.
The step response to a start step has the published proof strings and no pairs. A proving step is answered by its batch prover (`KeyedIOP.batchProver`) as in the joint batch prover, from the memory after its last step.
A start step is always admitted. A proving step has to be admitted by the joint batch prover, after the earlier proving steps. -/
def SharingRule.CoCommitted.staggeredProver (z : S.CoCommitted)
    (J : JointProvers fun i => (z.member i).iop)
    (secrets : Set (∀ i, (z.member i).iop.Secrets)) :
    StatefulProver (∀ i, (z.member i).iop.Keys) Unit
      (Fin (z.last + 1) ⊕ Σ i, DisclosedStep (z.member i).iop)
      (Publication × StepAnswer) :=
  let Z i := (z.member i).keyed.batchProver (z.member i).onTensors.IsValid
    (J.provers i) (z.member i).chosen .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := (∀ i, (z.member i).iop.Secrets) × J.Shared ×
      (∀ i, Option (Publication × (J.provers i).Memory)) ×
      (∀ i, Option (J.provers i).Memory)
    start _ x := do pure ((), x, ← J.draw, fun _ => none, fun _ => none)
    prove := fun keys (x, shared, first, latest) step requests =>
      let started i := (first i).elim
        ((J.provers i).startBatchProver (x i) (J.use shared i)) pure
      match step with
      | .inl i => do
        let made ← started i
        let (published, _) := made
        pure ((published, published.strings, []),
          x, shared, Function.update first i made, latest)
      | .inr ⟨i, step⟩ => do
        let made ← started i
        let (published, initial) := made
        let (answer, memory) ←
          (Z i).prove (keys i) ((latest i).getD initial) step requests
        pure ((published, answer), x, shared, Function.update first i made,
          Function.update latest i (some memory))
    Admits x earlier step requests := ∀ own ∈ step.getRight?,
      (z.batchProver J secrets).Admits x (earlier.filterMap (·.getRight?))
        own requests }

end Statements
