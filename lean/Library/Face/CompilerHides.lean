-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerHides.lean: the compiled files of a family of protocols as a service, the simulator that the compiler makes of the honest
provers, and the error of the compiler's theorem on zero knowledge.
Limits: drawn tapes, the name 0 in every slot, no receipts and no other files; one release, with no later proof on an anchor. The theorem is as strong as
the relation, the reports and the leak that an instance names.
-/
import Face.HidesForm
import Face.HidingAtString
import Face.SimulatorFacts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

def digestIn (file : Bytes) (offset : ℕ) : Digest := fun bit => (number ((file.drop offset).take 32)).testBit bit

/-- **The compiled files alone.** A batch shows its files and seals, a request its slot and, if it is in the relation, its file, a bit check the
bit check's files and the reports. Every slot seals the name 0. -/
def Honest.service (secrets : Secrets) : Service (proofsOnly T.Mode (List ProofFiles) Report) where
  State := T.Randomness × List (ProofFiles × List Bytes × List Report)
  start := do
    let randomness ← honest.sample
    let (commitment, files) ← (honest.release honest.first secrets randomness).asExperimentStep
    pure (commitment, files, randomness, [])
  batch := fun (randomness, bitChecks) mode requests => do
    let tape ← honest.seededTape mode
    let texts := requests.map fun request => (request.prompt, request.output)
    let files ← (honest.prove mode secrets randomness tape texts fun _ => littleEndian 32 0).asExperimentStep
    let shared := { (files 0).1 with client := [] }
    let seals (slot : ℕ) := if slot < (protocol mode).slots then
      (digestIn (files slot).2 4, digestIn (files slot).2 36, digestIn (files slot).1.client 37) else default
    let own (i : ℕ) := (honest.slot tape i,
      if ∃ text ∈ texts[i]?, honest.relation secrets mode text.1 text.2 then some (files (honest.slot tape i)).1.client else none)
    let evidence := (List.range (protocol mode).slots).map fun slot => (files slot).2
    pure ((shared, (shared.batch.drop 2).take 32, seals), own, randomness,
      bitChecks ++ [(shared, evidence, honest.reports secrets mode requests (honest.slot tape))])
  part := fun (randomness, bitChecks) batch _ => pure (bitChecks[batch]?, randomness, bitChecks)

def drawList (count length : ℕ) : RandomizedOracleAlgorithm (ℕ → Bytes) := do
  let drawn ← (List.range count).mapM fun _ => drawBytes length
  pure (drawn.getD · [])

/-- A constant answer at the inputs of the four seals, which the simulator programs and its own programs do not query. -/
def unasked (input : BitString) : Option Digest := if HasUse [6, 23, 24, 26] input then some default else none

/-- The programs of the simulator's core: the compiled honest side at the blank secrets, on a batch without requests, over seals that are
drawn and not hashed. It makes first attempts only on batches. -/
def Honest.drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report honest.verdictOf where
  Kept := T.Randomness
  start := RandomizedOracleAlgorithm.withValues unasked do
    let randomness ← honest.sample
    let (commitment, files) ← (honest.release honest.first honest.blank randomness).asExperimentStep
    pure (commitment, files, randomness)
  draft randomness mode := RandomizedOracleAlgorithm.withValues unasked do
    let tape ← honest.seededTape mode
    let drawn ← drawList (4 * (protocol mode).slots) 32
    let sealAt (slot kind : ℕ) := if kind = 2 ∧ (protocol mode).safeguard.isNone then default else digestIn (drawn (4 * slot + kind)) 0
    let prover := honest.strategy mode honest.blank randomness tape []
    let leaves := (List.range (protocol mode).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (sealAt slot kind)
    let (files, slots, outcome) ←
      ((protocol mode).writeBatch (honest.committers mode honest.blank randomness) prover leaves (retry := false)).asExperimentStep
    pure ⟨files, top slots, ⟨mode, outcome⟩, fun slot => ⟨sealAt slot 0, sealAt slot 1, sealAt slot 2, sealAt slot 3,
      (prover.seat slot).salt, (prover.seat slot).replySalt, neighbours slots [slot]⟩⟩
  bitChecked outcome := (protocol outcome.1).slots
  salts draft := do
    let slots := (protocol draft.outcome.1).slots
    let salts ← drawList slots 32
    let unshown ← drawList slots 32
    pure (salts, (List.range slots).map fun slot => (tagged 26 (unshown slot ++ littleEndian 32 0), (draft.slot slot).nameSeal))
  prompts mode := (protocol mode).prompts
  masks _ outcome := honest.masks outcome.1 outcome.2
  verdictMasks outcome := honest.verdictMasks outcome.1 outcome.2

/-- **The compiler's simulator**: the core of Face/Simulator, each batch and its bit check with the slots of its mode. Its table of answers may hold values at the start. -/
def Honest.simulator (table : Table := fun _ => none) : ServiceSimulator (proofsOnly T.Mode (List ProofFiles) Report) (List Bool × List ℕ) (List Report) :=
  let core slots := honest.drafter.simulatorFrom table slots
  { core (protocol honest.first).slots with
    batch := fun state mode requests (passes, seats) => (core (protocol mode).slots).batch state mode requests
      (passes, seats.filterMap fun slot => if inside : slot < (protocol mode).slots then some ⟨slot, inside⟩ else none) }

/-- The probability that among so many uniform choices of a copy some copy is chosen more often than it may serve. -/
def overload (copies serves batches : ℕ) : ℝ≥0∞ :=
  eventProbability (PMF.uniformOfFintype (Fin batches → Fin (copies - 1 + 1)))
    {choice | ∃ copy, serves < (Finset.univ.filter (choice · = copy)).card}

/-- The distance after b batches and q queries, counted once for the service and once for the simulator. "all" bounds the distinct queries of all parties
while first attempts are kept. A query meets a state of a transcript, a salted tree or a seal with probability 2^-256 each, and a part of a leaf or an inner
node that stays shut with probability "guess" or 2^-512; a search fails with probability below 2^-369, and a proof has at most as many searches as states.
A dropped first attempt and an overloaded copy are paid in full. "all" has room for the labels of states and the copies' roots; "each" bounds the parts and
inner nodes of one proof. -/
def hidingError (bounds : HidingBounds) (sizes : ProverSizes) (copies b q : ℕ) : ℝ≥0∞ :=
  let all : ℝ≥0∞ := q + 2 * sizes.start + sizes.states + copies + 8 + b * (sizes.batch + 8 * sizes.slots + 4)
  let each : ℝ≥0∞ := 3 * (sizes.oracles + 1) * (sizes.start + sizes.batch + 8 * sizes.slots)
  2 * ((b + 1) * bounds.abort + overload copies bounds.serves b +
    all * ((b + 5) * (sizes.states + sizes.oracles + 3 * sizes.slots + 2) + 4 * (copies + 2)) / 2 ^ 256 +
    (b + 4) * each * (all + each) * (bounds.guess + 1 / 2 ^ 512) + (b + 2) * sizes.states / 2 ^ 369)

end FlashProve.Compiler
