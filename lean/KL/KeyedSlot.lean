-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSlot.lean: a bit check that opens some slots of a batch only, and the service and simulator that show the first slots alone. Definitions. -/
import KL.FinalOwnTies
set_option autoImplicit false
noncomputable section
namespace FlashProve.Compiler
open VerifiableInference
variable {Mode Weights Safeguard Verdict Published Report LinkFile AtBatch : Type}
section
variable (protocol : Protocol Weights Safeguard Verdict)
/-- The files are those of Protocol.bitCheck, one for each slot that is opened. -/
def Protocol.readSome (evidence : List Bytes) (batch : Bytes × protocol.Outcome) : Check (List (ℕ × Verdict)) := do
  guard (evidence.length ≤ protocol.slots)
  evidence.mapM (protocol.slotRead batch)
/-- **Protocol.bitCheck without the test that all slots are opened.** -/
def Protocol.bitCheckSome (commitments : Commitment × Commitment) (files : ProofFiles) (evidence : List Bytes) (kept : KeptDigests := (none, none)) : Check (List (ℕ × Verdict)) :=
  protocol.checkBatch commitments files kept >>= protocol.readSome evidence
def Protocol.bitCheckSomeLinked (links : protocol.Links) (commitments : Commitment × Commitment) (files : ProofFiles) (linkFiles : LinkFiles) (evidence : List Bytes)
    (kept keptLinks : KeptDigests := (none, none)) : Check (List (ℕ × Verdict)) := do
  let (files, kept) ← protocol.resolve links commitments files linkFiles kept keptLinks
  protocol.bitCheckSome commitments files evidence kept
end
/-- Files and reports of the first slots. -/
def firstSlots (count : ℕ) (part : ProofFiles × List Bytes × List Report) : ProofFiles × List Bytes × List Report := (part.1, part.2.1.take count, part.2.2.take count)
/-- **Honest.linkingSimulator, which opens the first slots alone.** It reads no other report. -/
def Honest.firstSlotsSimulator {T : ServiceTypes} {Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
    (later : LinkStrategies protocol Secrets Tape) (table : VerifiableInference.Table) (count : ℕ) : LinkingSimulator (proofsOnly T.Mode (List ProofFiles) Report) (List ProofFiles) (List Bool × List ℕ) (List Report) :=
  { honest.linkingSimulator later table with part := (Drafter.simulator (verdictOf := honest.verdictOf) { (honest.linkingDrafter later).toDrafter with bitChecked outcome := min count (protocol outcome.1).slots } 0).part }
end FlashProve.Compiler
namespace VerifiableInference
variable {I : Interface} {LinkFile AtBatch AtPart : Type} (cut : I.Part → I.Part)
/-- The same service, which hands out only a cut of each part. -/
def Service.trimming (service : Service I) : Service I :=
  { service with part state batch ask := (service.part state batch ask).bind fun made => .done (made.1.map cut, made.2) }
/-- The same leak, with a cut of what an ask tells. -/
def trimmedLeak {Mode : Type} (cut : AtPart → AtPart) (leak : Batch Mode → PMF (AtBatch × AtPart)) (batch : Batch Mode) : PMF (AtBatch × AtPart) := (leak batch).map (Prod.map id cut)
end VerifiableInference
