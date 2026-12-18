-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.BatchNames
import Statements.Code.ProgramFiles
import Statements.Code.Provider
import Statements.Code.QueryCounts
import Statements.Renewals
import KL.OnceJudge
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The validity checks of judge models.** A length variant and a text pass them if they form a judge model of the implementation (`KL.Final.Judge`), which includes two checks, and its scripts have the form that indices need. Like the validity checks of verifier descriptions (`PassValidityChecks`), they have to be run but need not be read. -/
def PassJudgeChecks (contents : KL.Final.Files) (description : String) :
    Prop :=
  ∃ judge : KL.Final.Judge, judge.toFiles = contents ∧
    judge.statement = description ∧ judge.FormedOnce

/-! **Judge models: descriptions of a second model.** A _judge model_ has a verifier description of its own, with one length variant, and a text, which holds its class definition and protocol parameters. They pass the validity checks for judge models (`PassJudgeChecks`). Its logits are those of the function that the weights select (`Judge.iop`). -/
structure Judge where
  contents : KL.Final.Files
  description : String
  valid : PassJudgeChecks contents description

/-! **The length of a judge model's prompt.** The implementation reads the length $n$ of the judge model's secret prompt off the constraint block of its text (`KL.Says.Judging.ofText`). It is $0$ if the text has no such block. -/
def Judge.promptLength (J : Judge) : ℕ :=
  (KL.Says.Judging.ofText J.description).length

/-! **The conditions on a judge model's secrets.** The two conditions say which matrices count as the judge model's weights and as its safeguard. The implementation defines them (`KL.Says.Judging.meaning`) from the length variant and the settings in the text (`KL.Says.Judging.ofText`). The safeguard holds the judge model's prompt in the place of a classifier's. -/
def Judge.conditions (J : Judge) :
    ((List ℕ → Scalar) → Prop) × ((List ℕ → Scalar) → Prop) :=
  let X := KL.Says.Judging.ofText J.description
  let T := J.contents.schedules
  let M := X.meaning T J.contents.layout (X.Asks T)
  (M.Format, M.Shaped)

/-! **The tokens of a judge model.** The number of tokens and the first token are those of the length variant. All logits are set to $0$. -/
def Judge.model (J : Judge) : LanguageModel :=
  let terms := J.contents.schedules.terms
  ⟨terms.vocabulary, terms.start, 0⟩

/-! **The parameters of a judge model.** The judge model's parameters are those of its verifier description (`parametersOf`), with one slot in each track, no further settings and these conditions. -/
def Judge.parameters (J : Judge) : Parameters :=
  parametersOf ⟨J.contents, none, false⟩
    ⟨J.model, J.conditions.1, J.conditions.2⟩

/-! **The blank of a judge model.** The _blank_, which stands in for the judge model's secret prompt, is its model's first token followed by $n - 1$ tokens $0$. -/
def Judge.blank (J : Judge) : List Token :=
  J.model.firstToken.getD 0 :: List.replicate (J.promptLength - 1) 0

/-! **The protocol of a judge model.** The _protocol_ (`HolographicProtocol`) of a judge model (`Judge`) is the following. A request is well formed if it is well formed for the judge model's parameters (`Parameters.WellFormed`), and its prompt's tokens are the blank and at least one more.
The weights select one of the functions of the length variant (`KL.Bridge.pair`). The judge model's prompt (`KL.Judge.prompt`) replaces the first $n$ tokens of the request's prompt. If the function takes the result (`KL.Ends.Request.Valid`), bit $0$ says whether it objects (`KL.Behind.Beats`) to the text followed by the committed question (`KL.Ends.Model.withQuestion`), and bit $1$ whether the seed is $2^{256} - 1$. Otherwise, or if no function is selected, both are $0$. If the request's prompt has fewer than ten numbers, the judge model's prompt fills the missing ones (`request`), so the bits can reveal more about the judge model's prompt.
Every well-formed request of score $20$ is valid, and no other. So a proof doesn't say that the judge model would give the output, and the protocol has no next token. A slot has the bits of its request, or $0$ if it has none.
A batch is admitted if it has no more requests than slots. The rest is taken from the parameters as for FlashProve (`ParsedVerifierDescription.iop`). -/
def Judge.iop (J : Judge) : HolographicProtocol :=
  let Φ := J.parameters
  let WellFormed (prompt output : List Token) : Prop :=
    let r := request prompt output
    Φ.WellFormed prompt output ∧ J.blank <+: r.text ∧
      J.promptLength < r.promptLength
  let bits w g (prompt output : List Token) : ℕ :=
    let L := J.contents.layout
    let (w, g) : (List ℕ → ZMod HashCore.F128.p128) ×
      (List ℕ → ZMod HashCore.F128.p128) := (arrayOf w.1, arrayOf g.1)
    ((KL.Bridge.pair J.contents.schedules L)[L.branch w]?).elim 0 fun P =>
      let G := L.at .guard w g
      let r := KL.Ends.request (KL.Behind.joined
        (KL.Judge.prompt P.ends J.promptLength G)
        (prompt.take 10 ++ prompt.drop (10 + J.promptLength))) output
      if r.Valid P.ends.toTerms then
        (if KL.Behind.Beats P.ends (P.logits (L.at .weight w w))
          (P.ends.withQuestion G r.text) then 1 else 0) +
        if r.piece then 2 else 0
      else 0
  { Weights := Φ.weights.Secret, Safeguard := Φ.safeguard.Secret
    WellFormed
    ValidOutput _ prompt output :=
      WellFormed prompt output ∧ (request prompt output).score = 20
    nextToken _ _ := none
    bits _ := bits
    bitsAt _ w g texts slot :=
      texts[slot]?.elim 0 fun t => bits w g t.1 t.2
    weights := Φ.weights.encoding, safeguard := Φ.safeguard.encoding
    randomString := Φ.randomString
    BatchLayout := Φ.BatchLayout, describe := Φ.describe
    maxBatchSize _ := Φ.slots
    Admitted _ requests := requests.length ≤ Φ.slots
    Allows _ := Φ.Allows
    indices := Φ.publicIndex.toList, indexOf _ := 0
    BatchResult := Held, onlineBatch := Φ.verifier
    maskLength _ := 16 * (Φ.maskShape.map (· + 1)).prod
    acceptsSlot := Φ.acceptsSlot, readBits := Φ.readBits }

/-! **The prover setups of a judge model.** A _prover setup for a judge model_ (`Judge`) has a prover description that passes the implementation's validity check for a judge model's prover descriptions with the query bound (`queryBound`), and tables, as for FlashProve (`Tables`). -/
structure JudgeProverSetup (J : Judge) where
  description : KL.Klv.Scrolls
  accepted : let F := J.contents
    (KL.Says.Judging.ofText J.description).planned F.schedules F.layout
      F.oneTimeNames F.batchNames F.certificates description
      (queryBound F.schedules)
  oneTime : (ofSafeguard : Bool) → (publicArrays : Arrays Scalar) →
    (matrix : List ℕ → Scalar) → Arrays Scalar
  batch : J.iop.Secrets → List (List Token × List Token) → List Bytes →
    Arrays Scalar
  spareRows : J.iop.Secrets → List Bytes → List ℕ → Scalar

/-! **The commitment formats of a judge model.** Each secret has its commitment format in the judge model's parameters. -/
def Judge.format (J : Judge) : (ofSafeguard : Bool) → CommitmentFormat
  | false => J.parameters.weights
  | true => J.parameters.safeguard

/-! **The committed matrices of a judge model.** The committed matrices are defined as for FlashProve (`Tables.matrix`). -/
def JudgeProverSetup.matrix {J : Judge} (proverSetup : JudgeProverSetup J)
    (secrets : J.iop.Secrets) (ofSafeguard : Bool)
    (string : List Bytes) : List ℕ → Scalar :=
  let S := J.format true
  if ofSafeguard then
    within [S.columns - 1, S.rows + S.spareRows - 1] fun l =>
      if l.getD 1 0 < S.rows then arrayOf secrets.2.1 l
      else proverSetup.spareRows secrets string l
  else arrayOf secrets.1.1

/-! **Witnesses of a judge model.** A prover setup for a judge model (`JudgeProverSetup`) _has witnesses_ for given secrets if its tables meet the conditions on witnesses (`Tables.AreWitnesses`) for the judge model's protocol (`Judge.iop`). -/
def JudgeProverSetup.HaveWitnesses {J : Judge}
    (proverSetup : JudgeProverSetup J)
    (secrets : J.iop.Secrets) : Prop :=
  ∀ string : List Bytes,
    let F : KL.Final.PublicFiles := ⟨J.contents, none, false⟩
    let Φ := J.parameters
    let M ofSafeguard := proverSetup.matrix secrets ofSafeguard string
    (∀ ofSafeguard,
      let publicArrays := (J.format ofSafeguard).arrays string
      let σ :=
        proverSetup.oneTime ofSafeguard publicArrays (M ofSafeguard)
      σ 5 = M ofSafeguard ∧ (oneTimeProgramOf F proverSetup.description
        ofSafeguard false).Rules publicArrays σ) ∧
    ∀ p (texts : List (List Token × List Token)),
      texts.length ≤ Φ.slots →
      let σ := proverSetup.batch secrets texts string
      σ 5 = M false ∧ σ 12 = M true ∧ ∀ slot < Φ.slots,
        let Obey (own : Arrays Scalar) : Prop :=
          (batchProgramOf F proverSetup.description).Rules
            (Φ.arrays p string)
            (Φ.withOwn σ own)
        Obey (Φ.bitsArrays p slot
          (J.iop.bitsAt p secrets.1 secrets.2 texts slot)) ∧
        ∀ t ∈ texts[slot]?, J.iop.ValidOutput secrets.1 t.1 t.2 →
          ∀ own ∈ Φ.clientArrays p slot t.1 t.2, Obey own

/-! **The honest provers of a judge model.** The _honest provers_ of a prover setup for a judge model (`JudgeProverSetup`) are defined as those of a prover setup are (`ProverSetup.provers`), with the judge model's conditions on secrets (`Judge.conditions`), the online prover (`Parameters.onlineProver`) for the judge model's protocol (`Judge.iop`) and empty lists of scores. They are given the judge model's batch layout, of which there is only one. -/
def JudgeProverSetup.provers {J : Judge}
    (proverSetup : JudgeProverSetup J)
    (batchLayout : J.iop.BatchLayout) : HonestProvers J.iop :=
  let F : KL.Final.PublicFiles := ⟨J.contents, none, false⟩
  let program ofSafeguard linking :=
    oneTimeProgramOf F proverSetup.description ofSafeguard linking
      J.conditions
  let sample (program : ProverProgram) :=
    RandomTape.sample program.lines program.cells
  let sampleTwo : RandomizedAlgorithm (Bool → RandomTape) := do
    let ρ ← sample (program false false)
    let ρ' ← sample (program true false)
    pure fun ofSafeguard => if ofSafeguard then ρ' else ρ
  let committer (ofSafeguard : Bool) (M : List Bytes → List ℕ → Scalar)
      (ρ : Bool → RandomTape) (renewal : Option (Bool → RandomTape)) :=
    let S := J.format ofSafeguard
    S.committer renewal.isSome
      (program ofSafeguard renewal.isSome) M
      (fun string =>
        proverSetup.oneTime ofSafeguard (S.arrays string) (M string))
      fun line =>
        (if line = 0 then ρ else renewal.getD ρ) ofSafeguard line
  { Tape := Bool → RandomTape, sampleTape := sampleTwo
    LinkTape := Bool → RandomTape, sampleLinkTape := sampleTwo
    BatchTape := RandomTape
    sampleBatchTape _ :=
      sample (batchProgramOf F proverSetup.description)
    modelCommitter w := committer false fun _ => arrayOf w.1
    safeguardCommitter secrets :=
      committer true (proverSetup.matrix secrets true)
    onlineProver p secrets ρ renewal τ texts :=
      J.parameters.onlineProver p
        (batchProgramOf F proverSetup.description J.conditions.1)
        J.format (proverSetup.matrix secrets)
        (proverSetup.batch secrets texts) (J.iop.ValidOutput secrets.1)
        (J.iop.bitsAt p secrets.1 secrets.2 texts) texts
        (renewal.getD ρ) τ
    onlineRunsPerCopy :=
      batchesPerCopy F.schedules proverSetup.description
    alone _ := batchLayout
    scoresToTry _ := [] }

end Statements
