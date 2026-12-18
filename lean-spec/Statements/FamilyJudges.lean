-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.ArgumentCalls
import Statements.FamilyBatches
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {F J : ProtocolFamily}

/-! **Judged pairs.** For two protocol families (`ProtocolFamily`), a _judged pair_ consists of a protocol of each family, such that the model class of the first is judged by that of the second (`Spec.IsJudgedBy`), and the name and public fields of the judge model. -/
structure JudgedPair (F J : ProtocolFamily) where
  served : F.Name
  judge : J.Name
  name : String
  item : KL.Dsl.Judge
  isJudged : (F.protocol served).spec.IsJudgedBy
    (J.protocol judge).spec (name, item)

/-! **The served part and the judge part of a request.** The _served part_ of a request has all safeguard bits but that of the judge model and, if there is an outer formula, the flag bit. The _judge part_ is the input of the judge model (`judgeText`) with its judge bit, which is $0$ if the request has none. -/
def JudgedPair.split (pp : JudgedPair F J) (r : Request) :
    Request × List Token × Bool :=
  let s := (F.protocol pp.served).spec
  ({ r with bits := r.bits.filter fun (x, _) =>
      x ≠ pp.name ∧ ¬ (s.outerFlag.isSome ∧ x = "flag") },
    judgeText s pp.item r.toRequest, r.bits.lookup pp.name = some true)

/-! **The compiled IOP of a judge model.** This is what the compiler (`KeyedIOP.compiled`) makes of an inference protocol for a judge model (`InferenceProtocol`), with an indexer that makes the domain separators. It reads a model and the private parameters of a judge model off tensors (`TensorReaders`). Its requests are token sequences with a bit (`SpecOnTensors.judgeRequest`). Only its algorithms are used, so its relation has no conditions. -/
abbrev InferenceProtocol.judgeArgument {D} (P : InferenceProtocol D) :=
  P.toKeyed.compiled
    (R := ⟨Unit, _, _, List Token × Bool, ⊤, ⊤, ⊤⟩)
    ⟨P.read.model P.spec.resolvedText, P.read.judge P.spec.toSpec,
      fun (text, bit) =>
        (P.spec.onTensors P.read).judgeRequest text bit.toNat⟩
    () (some <$> P.makeSeparators)

/-! **The argument of a judged pair.** Take a judged pair (`JudgedPair`). Let $A$ be the argument of its first protocol, which is for the served part (`InferenceProtocol.argument`), and $B$ the compiled IOP of the judge model (`InferenceProtocol.judgeArgument`). The _argument of the judged pair_ is for the model class of the served model, with its judge model.

The indexer runs both indexers, and refuses if one does. Keys for requests are pairs. A pair supports a request if the first key supports its served part (`JudgedPair.split`) and, in case the judge model can read its input, the second key supports the judge part. Commit keys, commitments and commit proofs are lists: one entry of $A$ for the model, and for the constraints one of $A$ and two of $B$.
Each entry is checked by its commitment scheme, and lists of other lengths are refused. Only constraints with one judge model are opened.
The safeguard bits have to be those of the served part and the judge part, after the flag extension under the map that gives all names the bit $0$, and in reveal order (`KL.Eval.JudgeModels.bits`). $A$ verifies the served part. If the judge model can read its input (`SpecOnTensors.Takes`), then $B$ verifies the judge part, and otherwise the bit of the judge part has to be $1$. -/
def JudgedPair.argument (pp : JudgedPair F J) :
    PreprocessingArgument specRelation :=
  let A := (F.protocol pp.served).argument
  let B := (J.protocol pp.judge).judgeArgument
  let Takes := ((J.protocol pp.judge).spec.onTensors
    (J.protocol pp.judge).read).Takes
  { spec := (F.protocol pp.served).spec
    KeyName := A.KeyName × B.KeyName
    CommitKey := List CommitKey
    ProverKey := A.ProverKey × B.ProverKey
    VerifierKey := A.VerifierKey × B.VerifierKey
    index := do
      let some ((k, k'), keys) ← A.index | pure none
      let some ((j, j'), keys') ← B.index | pure none
      pure (some (([k], [k', j, j']), fun (p, q) =>
        let ((pk, vk), pk', vk') := (keys p, keys' q)
        ((pk, pk'), vk, vk')))
    Serves := fun (p, q) r => let (x, text, bit) := pp.split r
      A.Serves p x ∧ (Takes text → B.Serves q (text, bit))
    Commitment := List (Commitment × Bytes)
    CommitProof := List Bytes
    model :=
      { Opening := A.model.Opening
        opens | [k], [C], M, o => A.model.opens k C M o
              | _, _, _, _ => pure false
        verify | [k], [C], [π] => A.model.verify k C π
               | _, _, _ => pure false }
    constraints :=
      { Opening := A.constraints.Opening × B.model.Opening ×
          B.constraints.Opening
        opens
          | [k, j, j'], [C, D, D'], ⟨set, [(M, values)]⟩, (o, u, u') => do
            pure ((← A.constraints.opens k C ⟨set, []⟩ o) &&
              (← B.model.opens j D M u) &&
              (← B.constraints.opens j' D' values u'))
          | _, _, _, _ => pure false
        verify
          | [k, j, j'], [C, D, D'], [π, σ, σ'] => do
            pure ((← A.constraints.verify k C π) &&
              (← B.model.verify j D σ) && (← B.constraints.verify j' D' σ'))
          | _, _, _ => pure false }
    Proof := RequestProof × Option RequestProof
    verify
      | (key, key'), [C], [C', D, D'], r, (π, σ) => do
        let (x, text, bit) := pp.split r
        let s := (F.protocol pp.served).spec.toSpec
        pure (r.bits = KL.Eval.inOrder s (KL.Eval.withOuterFlag s ⊥
            (x.bits ++ [(pp.name, bit)])) &&
          (← A.verify key C C' x π) &&
          (← if Takes text
            then σ.elim (pure false) (B.verify key' D D' (text, bit))
            else pure bit))
      | _, _, _, _, _ => pure false }

/-! **Extractors for a model class with a judge model.** Four tensor extractors give the following extractors. The first two act on the commitments of the served part (`InferenceProtocol.extractor`). The other two extract from the digests of the judge model's commitments, and its model and private parameters are read off the tensors. -/
def JudgedPair.extractor (E E' G G' : TensorExtractor)
    (pp : JudgedPair F J) :
    pp.argument.Extractor :=
  let X := (F.protocol pp.served).extractor E E'
  let P := J.protocol pp.judge
  { model | [C], Q => X.model C Q
          | _, _ => none
    constraints
      | [C, (D, _), (D', _)], Q => do
        let values ← X.constraints C Q
        pure ⟨values.set, [(P.read.model P.spec.resolvedText (← G D Q),
          P.read.judge P.spec.toSpec (← G' D' Q))]⟩
      | _, _ => none }

/-! **The provider for a model class with a judge model.** A provider $P$ for the served part and a provider $Q$ for the judge model give the following provider.

Its domain consists of the secrets whose entries are in the domains of $P$ and $Q$.
$P$ commits to the model. Then $P$ commits to its constraints, and $Q$ to both of its secrets. A missing commit key is read as empty.
$P$ proves the served part of a request, and $Q$ proves the judge part if the judge model can read its input. -/
def JudgedPair.provider {pp : JudgedPair F J}
    (P : (F.protocol pp.served).argument.Provider)
    (Q : (J.protocol pp.judge).judgeArgument.Provider) :
    pp.argument.Provider :=
  let entry (keys : List CommitKey) i := keys.getD i ⟨[], [], none, {}⟩
  { Model := P.Model
    Constraints := P.Constraints × Q.Model × Q.Constraints
    model := P.model
    constraints := fun (g, u, h) =>
      { P.constraints g with judges := [(Q.model u, Q.constraints h)] }
    Holds := fun w (g, u, h) => P.Holds w g ∧ Q.Holds u h
    ModelState := P.ModelState
    State := P.State × Q.ModelState × Q.State
    commitModel keys w := do
      let ((C, π), state) ← P.commitModel (entry keys 0) w
      pure (([C], [π]), state)
    commitConstraints := fun keys state (g, u, h) => do
      let ((C, π), state) ← P.commitConstraints (entry keys 0) state g
      let ((D, σ), first) ← Q.commitModel (entry keys 1) u
      let ((D', σ'), second) ← Q.commitConstraints (entry keys 2) first h
      pure (([C, D, D'], [π, σ, σ']), state, first, second)
    modelOpening := P.modelOpening
    constraintsOpening := fun (state, first, second) =>
      (P.constraintsOpening state, Q.modelOpening first,
        Q.constraintsOpening second)
    prove := fun (key, key') (state, first, second) r => do
      let (x, text, bit) := pp.split r
      let (π, state) ← P.prove key state x
      let judge := J.protocol pp.judge
      if (judge.spec.onTensors judge.read).Takes text then
        let (σ, second) ← Q.prove key' second (text, bit)
        pure ((π, some σ), state, first, second)
      else pure ((π, none), state, first, second) }

/-! **Judged pairs with provers.** A _judged pair with provers_ adds a prover file for each protocol, with its proof bound (`InferenceProtocol`). The test of a sharing rule (`SharingRule`) has to pass on the list that consists of the first protocol alone, with its prover file and no link proof. -/
structure JudgedPair.WithProvers (S : SharingRule F) (J : ProtocolFamily)
    extends JudgedPair F J where
  servedProver : F.Prover
  judgeProver : J.Prover
  (servedBound judgeBound : ProofBound)
  haveBounds :
    (F.protocol served).proofBound servedProver =
      some servedBound ∧
    (J.protocol judge).proofBound judgeProver =
      some judgeBound
  tailsSuffice : S.mayShare [(served, servedProver, 0)]

/-! **Specified providers for a model class with a judge model.** Each is built (`JudgedPair.provider`) from two providers of honest provers that belong to the prover files (`KeyedIOP.provider`), for given sets of secrets. -/
def JudgedPair.WithProvers.providers {S : SharingRule F}
    (pp : JudgedPair.WithProvers S J)
    (secrets : Set (F.protocol pp.served).iop.Secrets)
    (secrets' : Set (J.protocol pp.judge).iop.Secrets) :
    Set pp.toJudgedPair.argument.Provider :=
  let I := (F.protocol pp.served).toKeyed
  let I' := (J.protocol pp.judge).toKeyed
  {provider | ∃ H join H' join',
    ⟨H, join⟩ ∈ I.provers pp.servedProver secrets ∧
    ⟨H', join'⟩ ∈ I'.provers pp.judgeProver secrets' ∧
    provider = JudgedPair.provider (I.provider _ _ _ H join secrets)
      (I'.provider _ _ _ H' join' secrets')}

/-! **Verifier inputs for a model class with a judge model.** The verifier inputs of both arguments are joined in the way that the argument of the judged pair expects them (`JudgedPair.argument`). -/
def VerifierInputs.besideJudge {pp : JudgedPair F J}
    (x : VerifierInputs (F.protocol pp.served).argument)
    (y : VerifierInputs (J.protocol pp.judge).judgeArgument) :
    VerifierInputs pp.argument where
  modelKey := [x.modelKey]
  constraintsKey := [x.constraintsKey, y.modelKey, y.constraintsKey]
  model := [x.model]
  constraints := [x.constraints, y.model, y.constraints]
  modelProof := [x.modelProof]
  constraintsProof := [x.constraintsProof, y.modelProof, y.constraintsProof]
  key := (x.key, y.key)
  proof := (x.proof, some y.proof)

end Statements
