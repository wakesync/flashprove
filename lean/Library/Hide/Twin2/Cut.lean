-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Cut.lean: the service's side as a maker of drafts that may abort (Hide/Twin2/DraftedA): the draft of Honest.drafter at the secrets and the batch's texts, over drawn
seals, from the kept release (Hide/Twin2/Kept: tree of slots, statements, first attempt), with what the tape tells. Two more differences from the drafter: the programs run
on the table without the values "unasked", and the seals are uniform digests (sealP), not drawn bytes (Hide/Twin2/SealLaws: one law). The cut: none unless the program of
the first attempt asks at most "asks" questions, its options have two bytes, the attempt is kept, and the masks follow (Honest.MasksFollow). Definitions, and what they read of the tape.
-/
import Hide.Twin2.SealedRuns

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The four labels of a slot; without a safeguard the verdict's is 0. The order of the draws is that of Protocol.seals. -/
def sealP (bitChecked : Bool) : PMF Labels :=
  (unif Digest).bind fun reply => (unif Digest).bind fun request => (unif Digest).bind fun name =>
    (if bitChecked then unif Digest else PMF.pure default).bind fun verdict => PMF.pure ![request, name, verdict, reply]

variable (secrets : Secrets) (batch : Batch T.Mode)

/-- What a batch reads of its tape: the prover and the slots of the requests (the value of Honest.Form.saltsOnline). -/
abbrev Dealt (protocol : T.Mode → Protocol T.Weights Safeguard Verdict) (batch : Batch T.Mode) : Type := (protocol batch.mode).Prover × (ℕ → ℕ)

def dealt (randomness : T.Randomness) (tape : Tape batch.mode) : Dealt protocol batch :=
  (honest.strategy batch.mode secrets randomness tape (batch.members.map fun member => (member.1.prompt, member.1.output)), honest.slot tape)

/-- Honest.told, from the slots. -/
def toldAt (slot : ℕ → ℕ) : Told Report :=
  let corrupted := batch.members.zipIdx.filter (·.1.2)
  ((corrupted.map fun member => honest.relation secrets batch.mode member.1.1.prompt member.1.1.output, corrupted.map fun member => slot member.2),
    honest.reports secrets batch.mode (batch.members.map (·.1)) slot)

/-- Honest.MasksFollow, from the prover and the slots. -/
def FollowsAt (deal : Dealt protocol batch) (outcome : (protocol batch.mode).Outcome) : Prop :=
  (∀ member ∈ batch.members.zipIdx, let request := member.1.1; let slot := deal.2 member.2
    slot < (protocol batch.mode).slots ∧ (∀ other < member.2, deal.2 other ≠ slot) ∧
    (honest.relation secrets batch.mode request.prompt request.output →
      (deal.1.seat slot).prompt = request.prompt ∧ (deal.1.seat slot).output = request.output ∧
      honest.masks _ outcome slot request.prompt request.output = some ((deal.1.seat slot).masks, (deal.1.seat slot).replyMask))) ∧
  ((protocol batch.mode).safeguard.isSome → ∀ slot < (protocol batch.mode).slots,
    (deal.1.seat slot).verdictMasks = honest.verdictMasks _ outcome slot ((toldAt honest secrets batch deal.2).2[slot]?.bind honest.verdictOf))

variable (asks : ℕ)

/-- The middle of a batch, which both sides run alike on the table: tree of slots, statements, first attempt; none at the cut. -/
def middle (kept : Kept) (deal : Dealt protocol batch) (labels : List Labels) (table : Table) :
    PMF (Option ((List (List Bytes) × Written (protocol batch.mode)) × Table)) :=
  (tabled (slotsOf (labels.map leafOf)).asExperimentStep table).bind fun tree =>
  (tabled (statementsOf kept deal.1.copy).asExperimentStep tree.2).bind fun statements =>
  let first := restFirst (protocol batch.mode) deal.1 kept tree.1 statements.1
  if ¬ first.asExperimentStep.QueryBound asks then PMF.pure none else
  (tabled first.asExperimentStep statements.2).map fun written =>
  let made := restFiles (protocol batch.mode) deal.1 kept tree.1 written.1
  if ¬ (written.1.1.length = 2 ∧ written.1.2.2.2 = true ∧ FollowsAt honest secrets batch deal made.2.2) then none else some ((tree.1, made), written.2)

/-- The draft from what is dealt. -/
def cutFrom (kept : Kept) (deal : Dealt protocol batch) (table : Table) : PMF (Option ((Draft (OutcomeOf protocol) × Told Report) × Table)) :=
  (eachP (fun _ => sealP (protocol batch.mode).safeguard.isSome) (List.range (protocol batch.mode).slots)).bind fun labels =>
  (middle honest secrets batch asks kept deal labels table).map <| Option.map fun made =>
    ((draftOf batch.mode made.1.2.1 made.1.1 made.1.2.2.2 (fun slot => labels.getD slot default) fun slot => ((deal.1.seat slot).salt, (deal.1.seat slot).replySalt),
      toldAt honest secrets batch deal.2), made.2)

/-- **The service's maker, cut.** The start is keptService's. -/
def serviceCut : MakerA T.Mode (List ProofFiles) (OutcomeOf protocol) Report where
  Kept := Kept × T.Randomness
  start table := tabled (honest.sample.bind fun randomness => (keepAt honest honest.first secrets randomness).asExperimentStep.bind fun kept =>
    .done ((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, kept, randomness)) table
  draft state batch table := (tabled (honest.seededTape batch.mode) table).bind fun tape =>
    cutFrom honest secrets batch asks state.1 (dealt honest secrets batch state.2 tape.1) tape.2

end FlashProve.Compiler.Twin2.Seals
