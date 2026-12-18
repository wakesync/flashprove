-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.VerifierDescription
/- The reading of files through the implementation's own functions, which the other checks compare with the implementation. ReadingEq proves the page's reading equal to it. -/
noncomputable section
open scoped Classical
namespace Statements.Before
def stepsOf (cfg : KL.Config) (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
    (rule : ℕ → LeafRule) :
    List KL.Move → KL.State → (oracles : ℕ) → List Step
  | [], _, _ => []
  | move :: moves, state, oracles =>
    match KL.step cfg state move with
    | none => []
    | some next =>
      let rest := stepsOf cfg matrix rule moves next
      match move with
      | .draw work counts made _ => .draw work counts made (matricesFor made matrix) ::
            rest oracles
      | .send i shape => .message i shape :: rest oracles
      | .commit i n rows =>
          .oracle i n rows (rule oracles) :: rest (oracles + 1)
      | .query i name choice row place entry =>
          .query i name choice row.top place.top entry.top ::
            rest oracles
      | .define i v terms =>
          if KL.ids terms ⊆ state.shown then
            .define i v terms ::
              rest oracles
          else rest oracles
      | .ghost fact =>
          match fact.told (· ⊆ state.shown) with
          | some (i, array) => .compute i array :: rest oracles
          | none => rest oracles
      | _ => rest oracles
def scheduleOf (cfg : KL.Config)
    (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar) (rule : ℕ → LeafRule)
    (moves : List KL.Move) (start : KL.State) : Schedule :=
  match KL.run cfg moves start with
  | none => ⟨[], [[⟨1, [], []⟩]], []⟩
  | some last =>
    let (shared, own) := last.checks.partition (·.shared cfg)
    { steps := stepsOf cfg matrix rule moves start 0
      equations := if last.final cfg
        then shared.map fun c => c.terms else [[⟨1, [], []⟩]]
      unveilEquations := own.map fun c => c.terms }
def formatOf (S : KL.System HashCore.F128.p128) (spareRows : ℕ)
    (condition : (List ℕ → Scalar) → Prop)
    (arrays : (string : List Bytes) → Arrays Scalar) (frame : Bytes := []) :
    CommitmentFormat where
  rows := S.rows - spareRows
  columns := S.code.len - S.tail
  tails := S.tail
  skipped := S.code.skip
  spareRows := spareRows
  IsSecret M := condition (arrayOf M)
  symbols := S.code.n
  copySymbols := (S.codeAt true).n
  radius := S.code.e
  proof linking second :=
    let proof := S.tie linking second
    ⟨scheduleOf (S.cfg false) S.gen (fun _ => .salted 3) proof.moves
      (S.start false), proof.z, proof.ans⟩
  arrays string i := if i ∈ S.once.book.base then arrays string i else 0
  label := S.frame
  proofLabel := S.bound
  index := (S.near false).map fun _ => frame
def parametersOf (F : KL.Final.PublicFiles) (model : LanguageModel)
    (W := F.meaning.Format) (G := F.meaning.Shaped) :
    Parameters :=
  let S := F.kernel
  let T := F.schedules
  let B := batchShapeOf T F.shared
  { weights := formatOf S.model 0 W (fun _ => S.onceData) T.model.indexFrame
    safeguard := formatOf S.safe S.index.spare G
      (S.feed · S.guardData) T.guard.indexFrame
    logits secret := model.logits
      (tensorsOf (F.layout.laid.headD []) (arrayOf secret.1))
    tokens := model.tokens
    firstToken := model.firstToken
    longest := B.longestIn B.reach
    slots := B.slots
    BatchLayout := BatchLayout B
    Admitted p := p.Admits
    describe p := (T.describe, p.bytes)
    index := some (T.indexFrame, fun string i => if i ∈ S.batch.book.base then S.feed string (T.data.leaves T.part) i else 0)
    batch second := scheduleOf S.config S.gen
      (fun i => match (KL.cardsAt S.cards second).getD i 0 with
        | 1 => .whole false | 16 => .whole true
        | 2 => .parts 2 | 4 => .parts 4 | 8 => .parts 8
        | _ => .salted 3)
      (S.online second) S.begin
    arrays p string i :=
      let placed : KL.Klv.Data := if F.shared then
        T.lists.map fun (id, distance, _) => (id, .pick (p.entries.mapIdx
          fun k e => if distance then k % B.track - e else e).toArray)
        else []
      if i ∈ S.batch.book.base
      then S.feed string ((placed ++ T.data).leaves T.part) i else 0
    randomString := S.index.pieces
    unveilArrays := 7 :: T.part.own.map (·.1)
    clientArrays _ slot prompt output :=
      let r := request prompt output
      if B.WellFormedFor r then some fun i index => B.clientArray T.terms.marked
        slot r ((T.part.own.map (·.1)).idxOf i) index
      else none
    bitsArrays _ slot verdict i index :=
      if i = T.told then verdict
      else if (T.part.own.map (·.1)).idxOf i = 9 ∧ index.headD 0 = slot
      then 1 else 0
    bitsBound := T.verdicts
    scores := {c | T.scores.testBit c}
    highestTemperature := T.hottest
    maskShape := T.maskShape }
end Statements.Before
