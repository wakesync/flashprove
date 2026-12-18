-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ProverDescriptions
import KL.RoomsProvider
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Tables: the prover's private arrays.** The provider computes _tables_, which are numbered arrays (`Arrays`) with the values that a proof is about, such as those that occur in the model's computation.

- The tables of a one-time proof depend on which secret it is for, on the public arrays and on the committed matrix.
- The tables of a batch depend on the batch layout, the secrets, the prompts and outputs, and the random string.

It also computes the spare rows under the safeguard, from the secrets and the random string. -/
structure Tables {models}
    (verifierDescription : ParsedVerifierDescription models) where
  oneTime : (ofSafeguard : Bool) → (publicArrays : Arrays Scalar) →
    (matrix : List ℕ → Scalar) → Arrays Scalar
  batch : verifierDescription.iop.BatchLayout →
    verifierDescription.iop.Secrets →
    List (List Token × List Token) → List Bytes → Arrays Scalar
  spareRows : verifierDescription.iop.Secrets → List Bytes →
    List ℕ → Scalar

/-! **The commitment format of either secret.** Each secret has its commitment format in the parameters of length variant $0$. -/
def ParsedVerifierDescription.format {models}
    (verifierDescription : ParsedVerifierDescription models) :
    (ofSafeguard : Bool) → CommitmentFormat
  | false => (verifierDescription.parameters 0).weights
  | true => (verifierDescription.parameters 0).safeguard

/-! **The committed matrices.** In this section, the _committed matrix_ of a secret (`CommitmentFormat.matrix`) is taken without the columns in front. It is the secret as an array (`arrayOf`), with the spare rows under it if it is the safeguard. -/
def Tables.matrix {models}
    {verifierDescription : ParsedVerifierDescription models}
    (T : Tables verifierDescription)
    (secrets : verifierDescription.iop.Secrets)
    (ofSafeguard : Bool) (string : List Bytes) : List ℕ → Scalar :=
  let S := verifierDescription.format true
  if ofSafeguard then
    within [S.columns - 1, S.rows + S.spareRows - 1] fun l =>
      if l.getD 1 0 < S.rows then arrayOf secrets.2.1 l
      else T.spareRows secrets string l
  else arrayOf secrets.1.1

/-! **Leaving out the scores.** A list of prompts and outputs _without its scores_ is the list of client requests (`ClientRequest`) that results from deleting the score of each prompt and taking the nonce $0$. -/
abbrev withoutScores (texts : List (List Token × List Token)) :
    List ClientRequest :=
  texts.map fun t => ⟨t.1.tail, t.2, 0⟩

/-! **Witnesses.** Tables (`Tables`) are _witnesses_ for a given prover description and secrets if the following holds for every random string. They are witnesses _for given batches_ if it holds with these in place of the admitted ones. These are lists of prompts, with their scores, and outputs, and may depend on the batch layout.
For each secret, array $5$ of the one-time tables is the committed matrix, and the tables obey the rules of the commit program (`oneTimeProgramOf`).
Take a list of prompts and outputs that a batch layout admits without its scores. Arrays $5$ and $12$ of the batch's tables are the two committed matrices.
At every slot, these tables obey the rules of the batch's prover program (`batchProgramOf`) with the own arrays (`Parameters.withOwn`) of a reader of the slot's safeguard bits. They also obey them with the client's own arrays, if its output is valid. -/
def Tables.AreWitnesses {models}
    {verifierDescription : ParsedVerifierDescription models}
    (T : Tables verifierDescription)
    (proverDescription : ParsedProverDescription verifierDescription)
    (secrets : verifierDescription.iop.Secrets)
    (batches : verifierDescription.iop.BatchLayout →
      List (List Token × List Token) → Prop :=
      fun p texts =>
        verifierDescription.iop.Admitted p (withoutScores texts)) :
    Prop :=
  ∀ string : List Bytes,
    let M ofSafeguard := T.matrix secrets ofSafeguard string
    (∀ ofSafeguard,
      let publicArrays :=
        (verifierDescription.format ofSafeguard).arrays string
      let σ := T.oneTime ofSafeguard publicArrays (M ofSafeguard)
      σ 5 = M ofSafeguard ∧ (oneTimeProgramOf
        (verifierDescription.variant 0)
        (proverDescription 0) ofSafeguard false).Rules publicArrays σ) ∧
    ∀ p (texts : List (List Token × List Token)),
      batches p texts →
      let Φ := verifierDescription.parameters p.1
      let σ := T.batch p secrets texts string
      σ 5 = M false ∧ σ 12 = M true ∧
      ∀ slot < Φ.slots,
        let Obey (own : Arrays Scalar) : Prop :=
          (batchProgramOf (verifierDescription.variant p.1)
              (proverDescription p.1)).Rules
            (Φ.arrays p.2 string) (Φ.withOwn σ own)
        Obey (Φ.bitsArrays p.2 slot
          (verifierDescription.iop.bitsAt p secrets.1 secrets.2
            texts slot)) ∧
        ∀ t ∈ texts[slot]?,
          verifierDescription.iop.ValidOutput secrets.1 t.1 t.2 →
          ∀ own ∈ Φ.clientArrays p.2 slot t.1 t.2, Obey own

/-! **The validity check of prover descriptions.** A prover description (`ParsedProverDescription`) _passes its validity check_ if there is one length variant and it passes the implementation's check for a single length variant, or if it passes the one for any number of length variants, with none of them restricted. Informally, these checks test that the verifier accepts a prover that follows the description, and that what this prover sends is masked. -/
abbrev ParsedProverDescription.Passes {models}
    {verifierDescription : ParsedVerifierDescription models}
    (proverDescription : ParsedProverDescription verifierDescription) : Prop :=
  (verifierDescription.last = 0 ∧
      (verifierDescription.variant 0).Planned (proverDescription 0)) ∨
    verifierDescription.rooms.Planned proverDescription fun _ => false

/-! **Prover setups.** A _prover setup_ for a verifier description (`ParsedVerifierDescription`) and a set of secrets determines honest provers (`ProverSetup.provers`). Where no secrets are named, the set holds all of them. A prover setup consists of the following.

The prover description (`ParsedProverDescription`) passes its validity check (`ParsedProverDescription.Passes`).
The prover starts from tables of the values in the model's computation, which are witnesses for the prover description and the secrets in the set (`Tables.AreWitnesses`).
Each well-formed request has a batch layout that admits it alone, without its score (`withoutScores`). The batch layout is the same for all requests, unless the prover description passes the validity check for any number of length variants. Each client request has a list of scores (`scoresToTry`). -/
structure ProverSetup {models}
    (verifierDescription : ParsedVerifierDescription models)
    (own : Set verifierDescription.iop.Secrets := .univ) where
  description : ParsedProverDescription verifierDescription
  accepted : description.Passes
  tables : Tables verifierDescription
  areWitnesses : ∀ secrets ∈ own,
    tables.AreWitnesses description secrets
  alone : List Token × List Token → verifierDescription.iop.BatchLayout
  hasRoom : ∀ prompt output,
    verifierDescription.iop.WellFormed prompt output →
    verifierDescription.iop.Admitted (alone (prompt, output))
      (withoutScores [(prompt, output)])
  sameBatchLayout : (∀ r r', alone r = alone r') ∨
    verifierDescription.rooms.Planned description fun _ => false
  scoresToTry : ClientRequest → List ℕ

/-! **The online prover of a batch.** Take parameters (`Parameters`) with a batch layout, a prover program (`ProverProgram`), the commitment formats of both secrets and, for each random string, their committed matrices and the tables of a batch (`Tables`). Take also the valid outputs, the safeguard bits of the slots, and the prompts and outputs of the batch. Let the copies have been made with the tapes $\rho$, and let $\tau$ be a further tape. These give the following _online prover_ (`OnlineProver`).
The prover program computes each mask from $\tau$ and the public arrays (`Parameters.arraysAt`) with the reader's own, or zeros for a client without arrays. It reads neither the random string nor the bits, which are taken to be empty and $0$.
The prover keeps an attempt in which the equations of the proof are solved, each client with a valid output accepts, and the bits of every slot are read off it.
It follows the prover program (`follow`) with the batch's tables and $\tau$. It starts from what the verifier starts from (`Parameters.start`), with the committed matrices and their encodings for the copies (`CommitmentFormat.encode`) under the listed numbers. -/
def Parameters.onlineProver (Φ : Parameters) (p : Φ.BatchLayout)
    (program : ProverProgram) (format : Bool → CommitmentFormat)
    (matrix : Bool → List Bytes → List ℕ → Scalar)
    (tables : List Bytes → Arrays Scalar)
    (Valid : List Token → List Token → Prop) (bits : ℕ → ℕ)
    (texts : List (List Token × List Token))
    (ρ : Bool → RandomTape) (τ : RandomTape) : OnlineProver :=
  let text (slot : ℕ) := texts.getD slot ([], [])
  let masks (point : Bytes) (slot : ℕ) : Bytes × Bytes :=
    let mask (own : Arrays Scalar) : Bytes := bytesOf 16 Φ.maskShape
      (program.mask τ (Φ.withOwn (Φ.arraysAt p [] point) own))
    (mask ((Φ.clientArrays p slot (text slot).1 (text slot).2).getD 0),
      mask (Φ.bitsArrays p slot 0))
  let Keeps (point : Bytes) (second : Bool) (held : Held) : Prop :=
    (∀ equation ∈ (Φ.batch second).equations, held.Solves equation) ∧
    ∀ slot < Φ.slots,
      (Valid (text slot).1 (text slot).2 →
        Φ.acceptsSlot p second held slot (masks point slot).1
          (text slot).1 (text slot).2) ∧
      Φ.readBits p second held slot (masks point slot).2 =
        some (bits slot)
  { masks
    prover second string sample sample' point :=
      let M ofSafeguard := matrix ofSafeguard string
      let copy (ofSafeguard : Bool) :=
        let S := format ofSafeguard
        (S.encode (ρ ofSafeguard) 1 S.copySymbols (M ofSafeguard)).2
      follow (tables string) τ
        (Keeps point second) (program.instructions second string) 0
        (withArrays [(5, M false), (4, (copy false).1),
            (1, (copy false).2), (12, M true), (11, (copy true).1),
            (8, (copy true).2)]
          (Φ.start p string sample sample' point)) }

/-! **The honest provers of tables and a prover description.** Tables (`Tables`) and a prover description for each length variant, with a batch layout for each request on its own and with lists of scores, give _honest provers_ (`HonestProvers`) as follows. The prover programs of the one-time proofs (`oneTimeProgramOf`) and the sizes of all tapes are those of length variant $0$. These programs are given the verifier description's conditions on weights and safeguards (`ConstrainedModel`), and those of batches the one on weights.
For the commitments, and for each renewal, a random tape (`RandomTape.sample`) is drawn for each secret.
Each secret has the committer of its commit program (`CommitmentFormat.committer`), for its committed matrix (`Tables.matrix`). After a renewal it has that of its link program, with the new tape, in which line $0$ is kept from the first. One tape is drawn for each batch.
The online prover (`Parameters.onlineProver`) has the parameters and the prover program (`batchProgramOf`) of the length variant that the batch layout names, the protocol's valid outputs and safeguard bits, and the tapes of the current copies.
Length variant $0$ of the verifier description and the prover description of that length variant give the number of batches for which a copy suffices (`batchesPerCopy`). The batch layouts and the lists of scores are the given ones. -/
def Tables.provers {models}
    {verifierDescription : ParsedVerifierDescription models}
    (T : Tables verifierDescription)
    (proverDescription : ParsedProverDescription verifierDescription)
    (alone :
      List Token × List Token → verifierDescription.iop.BatchLayout)
    (scoresToTry : ClientRequest → List ℕ) :
    HonestProvers verifierDescription.iop :=
  let F := verifierDescription.variant 0
  let program ofSafeguard linking :=
    oneTimeProgramOf F (proverDescription 0) ofSafeguard linking
      (verifierDescription.IsWeights, verifierDescription.IsSafeguard)
  let sample (program : ProverProgram) :=
    RandomTape.sample program.lines program.cells
  let sampleTwo : RandomizedAlgorithm (Bool → RandomTape) := do
    let ρ ← sample (program false false)
    let ρ' ← sample (program true false)
    pure fun ofSafeguard => if ofSafeguard then ρ' else ρ
  let committer (ofSafeguard : Bool) (M : List Bytes → List ℕ → Scalar)
      (ρ : Bool → RandomTape) (renewal : Option (Bool → RandomTape)) :=
    let S := verifierDescription.format ofSafeguard
    S.committer renewal.isSome
      (program ofSafeguard renewal.isSome) M
      (fun string =>
        T.oneTime ofSafeguard (S.arrays string) (M string))
      fun line =>
        (if line = 0 then ρ else renewal.getD ρ) ofSafeguard line
  { Tape := Bool → RandomTape
    LinkTape := Bool → RandomTape
    BatchTape := RandomTape
    sampleTape := sampleTwo
    sampleLinkTape := sampleTwo
    sampleBatchTape _ := sample (batchProgramOf F (proverDescription 0))
    modelCommitter w := committer false fun _ => arrayOf w.1
    safeguardCommitter secrets :=
      committer true (T.matrix secrets true)
    onlineProver p secrets ρ renewal τ texts :=
      let P := verifierDescription.iop
      (verifierDescription.parameters p.1).onlineProver p.2
        (batchProgramOf (verifierDescription.variant p.1)
          (proverDescription p.1) verifierDescription.IsWeights)
        verifierDescription.format (T.matrix secrets)
        (T.batch p secrets texts) (P.ValidOutput secrets.1)
        (P.bitsAt p secrets.1 secrets.2 texts) texts
        (renewal.getD ρ) τ
    onlineRunsPerCopy :=
      batchesPerCopy F.schedules (proverDescription 0)
    alone, scoresToTry }

/-! **The honest provers of a prover setup.** A prover setup (`ProverSetup`) has the honest provers (`Tables.provers`) of its tables, prover description, batch layouts and lists of scores. -/
def ProverSetup.provers {models}
    {verifierDescription : ParsedVerifierDescription models}
    {own} (proverSetup : ProverSetup verifierDescription own) :
    HonestProvers verifierDescription.iop :=
  proverSetup.tables.provers proverSetup.description proverSetup.alone
    proverSetup.scoresToTry

end Statements
