-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Derive
import Statements.Code.JudgeRelation
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K L : ValidityChecker}

/-! **Public parameters with a judge model.** For two validity checkers, these consist of public parameters (`PublicParameters`) for a model class, public parameters for a second model class by which the first is judged (`Spec.IsJudgedBy`), and the name and public fields of the judge model. -/
structure JudgedParameters (K L : ValidityChecker) where
  served : PublicParameters K
  judge : PublicParameters L
  name : String
  item : KL.Dsl.Judge
  isJudged : served.spec.IsJudgedBy judge.spec (name, item)

/-! **The compiled IOP of a judge model.** This is what the compiler (`KeyedIOP.compiled`) makes of the verifier description of a judge model, with an indexer that makes the domain separators. It reads a model and the private parameters of a judge model off tensors (`TensorReaders`). Its requests are token sequences with a bit (`SpecOnTensors.judgeRequest`). Only its algorithms are used, so its relation has no conditions. -/
abbrev judgeArgument (U : Translator L) (pp : PublicParameters L) :=
  (U.translate pp.description).compiled
    (R := ⟨Unit, _, _, List Token × Bool, ⊤, ⊤, ⊤⟩)
    ⟨U.read.model pp.spec.resolvedText, U.read.judge pp.spec.toSpec,
      fun (text, bit) =>
        (pp.spec.onTensors U.read).judgeRequest text bit.toNat⟩
    () (some <$> U.separators pp.description)

/-! **The served part and the judge part of a request.** The _served part_ of a request has all safeguard bits but that of the judge model and, if there is an outer formula, the flag bit. The _judge part_ is the input of the judge model (`judgeText`) with its judge bit, which is $0$ if the request has none. -/
def JudgedParameters.split (pp : JudgedParameters K L) (r : Request) :
    Request × List Token × Bool :=
  let s := pp.served.spec
  ({ r with bits := r.bits.filter fun (x, _) =>
      x ≠ pp.name ∧ ¬ (s.outerFlag.isSome ∧ x = "flag") },
    judgeText s pp.item r.toRequest, r.bits.lookup pp.name = some true)

/-! **FlashProve for a model class with a judge model.** Let $A$ be FlashProve on the served part (`flashProveArgument`), and $B$ the compiled IOP of the judge model (`judgeArgument`). The model class is that of the served model, with its judge model.

The indexer runs both indexers, and refuses if one does. Keys for requests are pairs. A pair supports a request if the first key supports its served part (`JudgedParameters.split`) and, in case the judge model can read its input, the second key supports the judge part. Commit keys, commitments and commit proofs are lists: one entry of $A$ for the model, and for the constraints one of $A$ and two of $B$.
Each entry is checked by its commitment scheme, and lists of other lengths are refused. Only constraints with one judge model are opened.
The safeguard bits have to be those of the served part and the judge part, after the flag extension under the map that gives all names the bit $0$, and in reveal order (`KL.Eval.JudgeModels.bits`). $A$ verifies the served part. If the judge model can read its input (`SpecOnTensors.Takes`), then $B$ verifies the judge part, and otherwise the bit of the judge part has to be $1$. -/
def judgedArgument (T : Translator K) (U : Translator L)
    (pp : JudgedParameters K L) : PreprocessingArgument specRelation :=
  let A := flashProveArgument T pp.served
  let B := judgeArgument U pp.judge
  let Takes := (pp.judge.spec.onTensors U.read).Takes
  { spec := pp.served.spec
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
        let s := pp.served.spec.toSpec
        pure (r.bits = KL.Eval.inOrder s (KL.Eval.withOuterFlag s ⊥
            (x.bits ++ [(pp.name, bit)])) &&
          (← A.verify key C C' x π) &&
          (← if Takes text
            then σ.elim (pure false) (B.verify key' D D' (text, bit))
            else pure bit))
      | _, _, _, _, _ => pure false }

/-! **Extractors for a model class with a judge model.** Four tensor extractors give the following extractors. The first two act on the commitments of the served part (`TensorExtractor.reading`). The other two extract from the digests of the judge model's commitments, and its model and private parameters are read off the tensors. -/
def judgedExtractor (E E' F F' : TensorExtractor) (T : Translator K)
    (U : Translator L) (pp : JudgedParameters K L) :
    (judgedArgument T U pp).Extractor :=
  let X := E.reading E' T pp.served
  let t := pp.judge.spec
  { model | [C], Q => X.model C Q
          | _, _ => none
    constraints
      | [C, (D, _), (D', _)], Q => do
        let values ← X.constraints C Q
        pure ⟨values.set, [(U.read.model t.resolvedText (← F D Q),
          U.read.judge t.toSpec (← F' D' Q))]⟩
      | _, _ => none }

/-! **The provider for a model class with a judge model.** A provider $P$ for the served part and a provider $Q$ for the judge model give the following provider.

Its domain consists of the secrets whose entries are in the domains of $P$ and $Q$.
$P$ commits to the model. Then $P$ commits to its constraints, and $Q$ to both of its secrets. A missing commit key is read as empty.
$P$ proves the served part of a request, and $Q$ proves the judge part if the judge model can read its input. -/
def judgedProvider {T : Translator K} {U : Translator L}
    {pp : JudgedParameters K L} (P : (flashProveArgument T pp.served).Provider)
    (Q : (judgeArgument U pp.judge).Provider) :
    (judgedArgument T U pp).Provider :=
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
      if (pp.judge.spec.onTensors U.read).Takes text then
        let (σ, second) ← Q.prove key' second (text, bit)
        pure ((π, some σ), state, first, second)
      else pure ((π, none), state, first, second) }

/-! **Public parameters with a judge model, for a prover.** These add two prover descriptions, which pass their prover-description checks with the given proof bounds (`ValidityChecker`). The verifier and prover descriptions of the served model, alone and with no link proof, also pass the shared-commitment check. -/
structure JudgedProverParameters (K L : ValidityChecker)
    extends JudgedParameters K L where
  servedProver : K.ProverDescription
  judgeProver : L.ProverDescription
  (servedBound judgeBound : ProofBound)
  proversPass :
    K.checkProverDescription served.description servedProver =
      some servedBound ∧
    L.checkProverDescription judge.description judgeProver =
      some judgeBound
  tailsSuffice : K.checkShared [(served.description, servedProver, 0)]

/-! **Specified providers for a model class with a judge model.** Each is built (`judgedProvider`) from two providers of honest provers that the prover descriptions specify (`KeyedIOP.provider`), for given sets of secrets. -/
def JudgedProverParameters.providers
    (pp : JudgedProverParameters K L) (T : Translator K)
    (U : Translator L)
    (secrets : Set (T.translate pp.served.description).iop.Secrets)
    (secrets' : Set (U.translate pp.judge.description).iop.Secrets) :
    Set (judgedArgument T U pp.toJudgedParameters).Provider :=
  let I := T.translate pp.served.description
  let I' := U.translate pp.judge.description
  {provider | ∃ H join H' join',
    ⟨H, join⟩ ∈ I.provers pp.servedProver secrets ∧
    ⟨H', join'⟩ ∈ I'.provers pp.judgeProver secrets' ∧
    provider = judgedProvider (I.provider _ _ _ H join secrets)
      (I'.provider _ _ _ H' join' secrets')}

end Statements
