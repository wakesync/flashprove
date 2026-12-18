-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The IOP of the text. Schedules, formats, parameters and the compiler are those of ../lean-spec/Statements. -/
import Protocol.Key
import Statements.Code.VerifierDescription
noncomputable section
open scoped Classical
namespace Readable
open Statements

/-! ## A program -/
/-- Each draw takes the next toss. -/
def stepsOf (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar) : List Step → List Toss → List Statements.Step
  | [], _ | .draw :: _, [] => []
  | .draw :: l, t :: ts =>
      .draw t.work (t.runs.toList.map (·.1)) t.made.toList (matricesFor t.made.toList matrix) :: stepsOf matrix l ts
  | .send id shape :: l, ts => .message id shape :: stepsOf matrix l ts
  | .commit id n rows rule :: l, ts => .oracle id n rows (leafRuleOf rule) :: stepsOf matrix l ts
  | .query id oracle positions opened n rows :: l, ts => .query id oracle positions opened n rows :: stepsOf matrix l ts
  | .define id params body :: l, ts => .define id params body :: stepsOf matrix l ts
  | .ghost id g :: l, ts => .compute id g :: stepsOf matrix l ts
def Key.schedule (K : Key) (P : Program) (brought : List ℕ) : Schedule :=
  let (proof, readers) := split brought P.checks
  ⟨stepsOf (matricesOf K.kinds) P.run P.tosses, proof.map (·.terms), readers.map (·.terms)⟩
/-- A public array, given the entries of the batch's layout and the random string. -/
def Key.array (K : Key) (layout : List ℕ) (string : List Bytes) : Origin → List ℕ → Scalar
  | .zero | .secret => 0
  | .drawn run kind => drawnArray (matricesOf K.kinds) (numbersOf (K.strings.map (·.2)) string run) kind
  | .listed shape entries => listedArray shape entries
  | .placed shape back => listedArray shape (.pick (layout.mapIdx fun k e => if back then k % K.spans - e else e).toArray)

/-! ## A key -/
/-- What the text doesn't fix about a committed secret. The labels are hashed first. No verifier reads the condition. -/
structure Named where
  (label proofLabel indexLabel : Bytes)
  IsSecret : (List ℕ → Scalar) → Prop
/-- **What the text doesn't fix.** The files hold the circuits' addresses (Program.Computes).
Index commitments are keys, which are checked. -/
structure Free where
  (weights safeguard : Named)
  (batchLabel indexLabel : Bytes)
  files : ℕ → ByteArray
  indexCommitments : ByteArray
variable (K : Key) (X : Free)
/-- Both attempts of a proof run the same program. -/
def Key.format (C : Committed) (N : Named) : CommitmentFormat :=
  { C with
    spareRows := C.spare, radius := 0, IsSecret M := N.IsSecret (arrayOf M), label := N.label, proofLabel := N.proofLabel
    proof linking _ := let P := if linking then C.link else C.commit; ⟨K.schedule P [], P.result.1, P.result.2⟩
    arrays string i := K.array [] string (C.commit.origin X.files i)
    index := if C.commit.index.isSome then some N.indexLabel else none }
def Key.shape : BatchShape :=
  { slots := K.slots, usableSlots := if K.terms.prompted.isSome then K.slots / 2 else K.slots
    track := K.spans, positions := K.terms.rows, tokens := K.terms.vocabulary
    earliest j := (K.batch.earliest.map (·.getD j 0)).foldr max 0
    firstToken := K.terms.start, question := K.terms.question, classifier := K.terms.prompted
    limit := if K.terms.shut = 0 then none else some K.terms.shut }
/-- As parametersOf of the statements, with the text's programs. -/
def Key.parameters (B := K.shape) : Statements.Parameters :=
  let place i := (K.batch.own.map (·.id)).idxOf i
  let arrays layout string i := K.array layout string (K.batch.origin X.files i)
  { weights := K.format X K.weights X.weights, safeguard := K.format X K.safeguard X.safeguard, logits _ := 0
    tokens := B.tokens, firstToken := B.firstToken, longest := B.longestIn B.reach, slots := B.slots
    scores := {c | K.scores.testBit c}, highestTemperature := K.hottest, bitsBound := K.verdicts
    BatchLayout := BatchLayout B, Admitted p := p.Admits, describe p := (X.batchLabel, p.bytes)
    batch _ := K.schedule K.batch K.batch.brought, arrays p := arrays p.entries
    index := some (X.indexLabel, fun string i => K.array [] string (K.batch.origin X.files i).unplaced)
    randomString := K.strings.flatMap fun (name, length) => (List.range length).map (name ++ littleEndian 8 ·)
    unveilArrays := K.batch.brought, maskShape := tops K.batch.mask
    clientArrays _ slot prompt output := let r := request prompt output
      if B.WellFormedFor r then some fun i index => B.clientArray K.terms.marked slot r (place i) index else none
    bitsArrays _ slot bits i index := if i = K.batch.told then bits else if place i = 9 ∧ index.headD 0 = slot then 1 else 0 }

/-! ## Several keys on the commitments of the first -/
variable {last : ℕ} (Φ : Fin (last + 1) → Statements.Parameters)
/-- As ParsedVerifierDescription.iop of the statements, without four fields that only provers and comparisons read. -/
def iopOf : HolographicProtocol :=
  let longest := Finset.univ.sup fun i => (Φ i).longest
  { Weights := (Φ 0).weights.Secret, Safeguard := (Φ 0).safeguard.Secret
    weights := (Φ 0).weights.encoding, safeguard := (Φ 0).safeguard.encoding, randomString := (Φ 0).randomString
    WellFormed := Parameters.WellFormed { Φ 0 with longest }
    BatchLayout := Σ i, (Φ i).BatchLayout, maxBatchSize p := (Φ p.1).slots, describe p := (Φ p.1).describe p.2
    Admitted p requests := (Φ p.1).Admitted p.2 requests ∧ ∀ r ∈ requests,
      { Φ 0 with longest }.WellFormed (0 :: r.prompt) r.output → (Φ p.1).WellFormed (0 :: r.prompt) r.output
    Allows p := (Φ p.1).Allows
    indices := (List.ofFn fun i => (Φ i).publicIndex).reduceOption, indexOf p := p.1
    BatchResult := Statements.Held, onlineBatch p := (Φ p.1).verifier p.2
    maskLength p := 16 * ((Φ p.1).maskShape.map (· + 1)).prod
    acceptsSlot p := (Φ p.1).acceptsSlot p.2, readBits p := (Φ p.1).readBits p.2
    nextToken _ _ := none, ValidOutput _ _ _ := False, bits _ _ _ _ _ := 0, bitsAt _ _ _ _ _ := 0 }

/-! ## The condition on a circuit's file -/
/-- Wire cells * k + r of card k is a sum of 16, 2 or 1 gates, or an input. A gate multiplies the wires at two addresses. -/
def Circuit.Solves (c : Circuit) (file : ByteArray) (input wire : ℕ → Scalar) : Prop :=
  let gates := 16 * c.sixteens + 2 * c.twos + c.ones
  let at' i := wire (number ((file.data.toList.drop (4 * i)).take 4) % (c.cells * c.cards))
  ∀ k < c.cards,
    let sums (first gate count width : ℕ) := ∀ r < count, wire (c.cells * k + (first + r)) =
      ∑ f ∈ Finset.range width, let i := 2 * gates * k + (gate + width * r + f); at' i * at' (gates + i)
    sums 0 0 c.sixteens 16 ∧ sums c.sixteens (16 * c.sixteens) c.twos 2 ∧
    sums (c.sixteens + c.twos) (16 * c.sixteens + 2 * c.twos) c.ones 1 ∧
    ∀ r < c.fed, wire (c.cells * k + (c.sixteens + c.twos + c.ones + r)) = input (c.cards * r + k)
/-- Every input has a solution, with 0 on the wires behind the inputs: the circuit refuses nothing. -/
def Circuit.Solvable (c : Circuit) (file : ByteArray) : Prop := ∀ input, ∃ wire, c.Solves file input wire ∧
  ∀ k < c.cards, ∀ r < c.cells, c.sixteens + c.twos + c.ones + c.fed ≤ r → wire (c.cells * k + r) = 0
/-- Some messages, coins and symbols lead to this result. -/
inductive Reaches {α : Type} (a : α) : Verifier α → Prop
  | accept : Reaches a (.accept a)
  | message {n next} (x) : Reaches a (next x) → Reaches a (.message n next)
  | oracle {name format next} : Reaches a next → Reaches a (.oracle name format next)
  | toss {work n next} (x) : Reaches a (next x) → Reaches a (.toss work n next)
  | query {name places next} (x) : Reaches a (next x) → Reaches a (.query name places next)
/-- **The program has a solvable circuit, and every solution has the program's outputs**, in every run from this start,
accepted or not, and for all secret words. -/
def Program.Computes (P : Program) (files : ℕ → ByteArray) (R : Schedule) (start : Held) (indexSample : Bytes) : Prop :=
  ∃ c ∈ P.circuit, c.Solvable (files c.file) ∧ ∀ words held,
    let start := (fun i => if c.words = some i then words else start.1 i, start.2)
    Reaches held ({ R with equations := [] }.runUnderKey start indexSample) →
    ∀ wire, c.Solves (files c.file) (fun r => (c.inputs.map (held.1 · [r])).sum) wire →
      ∀ k < c.cards, ∀ i < c.handed, wire (c.cells * k + i) = held.1 c.outputs [k, i]
def Key.BatchComputes : Prop := ∀ p string sample sample' indexSample, K.batch.Computes X.files ((K.parameters X).batch false)
  ((K.parameters X).start p string sample sample' indexSample) indexSample
def Key.CommitComputes (C : Committed) (N : Named) : Prop := C.commit.index.isSome → ∀ string point answer indexSample,
  C.commit.Computes X.files (K.schedule C.commit []) ((K.format X C N).start string point answer indexSample) indexSample
end Readable
