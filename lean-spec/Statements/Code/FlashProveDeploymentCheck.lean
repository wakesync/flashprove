-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Deployments
import Statements.Code.FlashProveEqualityInterpreter
import Statements.Code.FlashProveJudges
import Statements.Code.FlashProvePartialCheck
set_option autoImplicit false
namespace Statements

/-! **All results, or none.** This program computes each result once, and fails if one is missing. -/
def allResults {n : ℕ} {α : Type} (f : Fin n → Option α) :
    Option (Fin n → α) :=
  let results := Vector.ofFn f
  if all : ∀ i : Fin n, results[i].isSome
  then some fun i => results[i].get (all i) else none

/-! **The check of shared commitments.** This program is given a sharing map and, for each batch prover, length variant $0$ as parsed, its prover description and its number of links.
Each commitment is named, for one kind of secret and in one form. There are at most $2^{16}$ copies. Commit proofs show no further answers, and the random tails of a commitment suffice for all that its batch provers open (`KL.Klp.Rooms.stack`).
Batch provers that share weights write them alike (`writtenForm`); the clause on further settings always holds (`KL.Says.Fix.Fixes.idle`). Those that share a safeguard read it alike (`KL.Klp.Rooms.second`) and ask the same of its spare rows, which read no public data. -/
def checkSharing (w : SharingMap)
    (F : Fin w.batchProvers → KL.Final.PublicFiles)
    (X : Fin w.batchProvers → KL.Klv.Scrolls) (links : Fin w.batchProvers → ℕ) :
    Bool :=
  let T i := (F i).schedules
  let sides := Vector.ofFn fun i => let own := KL.Klp.Rooms.stack (T i) (X i)
    (own false, own true)
  let stack (i : Fin w.batchProvers) g := bif g then sides[i].2 else sides[i].1
  let number := w.commitmentOf
  let written i := writtenForm (F i).toFiles false
  let read i := (KL.Klp.Rooms.second (T i) (F i).layout
      ((F i).further.map (·.1)),
    ((X i).fills.getD 0 {}).knows.filter (· ∉ (T i).index.here.claims))
  decide (∀ k, ∃ i g, number i g = k) &&
  decide (∑ i, (links i + 1) ≤ 2 ^ 16) &&
  decide (∀ i j, number i false ≠ number j true) &&
  decide (∀ i j g, number i g = number j g →
    ((stack i g).form == (stack j g).form)) &&
  decide (∀ i g, (stack i g).only ∧ (∑ j with number j g = number i g,
      ((stack j g).once + links j * (stack j g).link)) + 2 ≤
    (stack i g).form.1.1.reach (stack i g).form.1.2.2.1) &&
  decide (∀ i j, i ≠ j → number i false = number j false →
    written i = written j ∧ (F j).further.all (·.1.fixes.idle)) &&
  decide (∀ i j, i ≠ j → number i true = number j true →
    read i = read j ∧ (T i).index.reads = [])

/-! **The check of same-weights proofs in a sharing map.** Given summaries of the length variants and of the same-weights proofs, this program tests that committing proofs belong to their references. If there are same-weights proofs, it runs the implementation's check (`KL.Bond.circle`), and tests that their batch provers keep to the number of batches that this computes. -/
def checkSameWeightsProofs (w : SharingMap)
    (first : Fin w.batchProvers → KL.Bond.Seat)
    (all : List KL.Bond.Seat) (tie : Fin w.comparisons → KL.Bond.Twin)
    (batches : Fin w.batchProvers → ℕ) : Bool :=
  let placed : List KL.Bond.Placed := List.ofFn fun e =>
    (w.batchProverOf e, w.referenceOf e, (tie e).strap)
  (∀ j, w.referenceOf (w.committing j) = j) ∧
  (w.comparisons ≠ 0 → KL.Bond.circle (List.ofFn first) all placed) ∧
  ∀ e, let i := w.batchProverOf e
    batches i ≤ KL.Bond.batchesOf placed i (first i)

/-! **Uniform batch provers.** This program tests that same-weights proofs for one reference have the same pairs (`SameWeightsVerifierDescription.pairs`) and batch provers that write the weights alike. The clause on further settings always holds (`KL.Says.Fix.Fixes.idle`). -/
def areUniform (w : SharingMap) (F : Fin w.batchProvers → KL.Final.PublicFiles)
    (tie : Fin w.comparisons → KL.Bond.Twin) : Bool :=
  let written e := writtenForm (F (w.batchProverOf e)).toFiles false
  (∀ i, (F i).further.all (·.1.fixes.idle)) ∧
  ∀ e e', w.referenceOf e = w.referenceOf e' →
    written e = written e' ∧ (tie e).pairs = (tie e').pairs

/-! **The compatibility check of FlashProve.** This program parses the descriptions of batch provers and same-weights proofs.
It runs two checks (`checkSharing`, `checkSameWeightsProofs`). It also tests that there are at most $16$ batch provers and at most $16$ judge models. It returns whether the batch provers are uniform (`areUniform`). -/
def flashProveCompatibilityCheck : CompatibilityCheck
    ⟨flashProveTranslator, flashProveExtendedProverCheck, judgeModelTranslator,
      flashProveSameWeightsTranslator⟩ :=
  fun w service _ tie => do
    let data i := withCommonTape ((service i).2.1.programs 0)
    let F ← allResults fun i => (service i).1.parsed.map fun F =>
      (F 0, List.ofFn fun c => KL.Bond.seatOf [] (F c).schedules (data i))
    let R ← allResults fun e => (tie e).1.parsed
    let T i := (F i).1.schedules
    let twin ← allResults fun e => let i := w.batchProverOf e
      some (KL.Bond.twinOf [] false (T i) (R e) { (tie e).2 with
        model := (data i).model, link := (data i).link, fills := [] })
    guard (checkSharing w (F · |>.1) data (service · |>.2.2.links) &&
      checkSameWeightsProofs w (fun i => KL.Bond.seatOf [] (T i) (data i))
        (List.ofFn (F · |>.2)).flatten twin (service · |>.2.2.batches) &&
      w.batchProvers ≤ 16 && w.judges ≤ 16)
    pure (areUniform w (F · |>.1) twin)

end Statements
