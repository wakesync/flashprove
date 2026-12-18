-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Equality
import Statements.Code.FlashProveChecks
set_option autoImplicit false
namespace Statements

/-! **Raw same-weights descriptions.** A _raw same-weights description_ has the raw form of a length variant (`RawVerifierDescription`), whose string of index commitments is the tag and the index commitment for the commit proof of the weights, and the start of the note that the program writes into its cached check. -/
structure SameWeightsDescription where
  raw : RawVerifierDescription
  note : String

/-! **The parsed same-weights description.** This program parses it by the implementation's parser. -/
def SameWeightsDescription.parsed (e : SameWeightsDescription) :
    Option KL.Bond.Root :=
  match KL.Main.papers e.raw.texts with
  | .ok (B, true) => some
    (KL.Bond.rootOf B (KL.Main.laidOf e.raw.texts).1 e.raw.certificates)
  | _ => none

/-! **The cached check of a same-weights description.** This is the file that the same-weights program writes once its checks pass beside length variant $0$ (`KL.Bond.keptSealed`). -/
def SameWeightsDescription.cached (e : SameWeightsDescription)
    (description : VerifierDescription) : Option ByteArray :=
  let raw := description.raw 0
  KL.Bond.keptSealed raw.statement raw.tokens e.raw.certificates raw.pin
    e.raw.pin raw.texts e.raw.texts e.note e.raw.indexCommitments

/-! **The check of a same-weights description.** This program tests that a cached check is written, and that a proof has one slot and the safeguard bits $0$ alone. It returns the tensors that the reference format lists if its commit-key label says that it names no model, and otherwise that all are compared. -/
def checkSameWeights (description : VerifierDescription)
    (e : SameWeightsDescription) : Option Compared :=
  e.parsed.bind fun R =>
    if (e.cached description).isSome ∧
        R.papers.slots = 1 ∧ R.papers.verdicts = 1 then
      some (if R.alone then some (((R.layout.laid.headD []).filter
        (·.n.kind = .weight)).map fun x => (x.n.layer, x.n.key)) else none)
    else none

/-! **The check of a same-weights prover description.** This program runs the implementation's check (`KL.Bond.plans`), with the programs of length variant $0$ for the commit proof of the weights, and returns how many proofs a copy serves. -/
def checkSameWeightsProver (description : VerifierDescription)
    (data : ProverDescription) (e : SameWeightsDescription)
    (own : KL.Klv.Scrolls) : Option ℕ :=
  let raw := description.raw 0
  let Z := { own with
    model := (data.programs 0).model, link := (data.programs 0).link }
  description.parsed.bind fun F => e.parsed.bind fun R =>
    if KL.Bond.plans false raw.statement raw.tokens e.raw.certificates
        raw.pin e.raw.pin raw.texts e.raw.texts Z then
      some ({ Z with fills := [] }.serves (R.on (F 0).schedules false).pair)
    else none

/-! **The same-weights validity checker of FlashProve.** This is the same-weights validity checker (`SameWeightsChecker`) whose entries are the programs of this section. -/
abbrev flashProveSameWeightsChecker : SameWeightsChecker flashProveChecker :=
  { Description := SameWeightsDescription
    ProverDescription := KL.Klv.Scrolls
    check := checkSameWeights, checkProver := checkSameWeightsProver
    publishedSeparators e := e.parsed.elim ([], [], []) fun R =>
      (R.papers.guard.frame, R.papers.guard.bound, R.papers.describe) }

/-! **The call of the same-weights program.** This applies the function that the same-weights program calls on a cached check to a reference commitment, a commitment to weights, the strings of a proof, a request and an opening, and returns the exit code. -/
def runSameWeightsVerifier
    (description : flashProveChecker.VerifierDescription)
    (e : flashProveSameWeightsChecker.Description) (logging : Bool)
    (M C : Commitment) (proof : ProofStrings) (r : ProofRequest)
    (opening : Bytes) : ℕ :=
  let b := List.toByteArray
  (e.cached description).elim 1 fun file =>
    (KL.Bond.exit (KL.Bond.onKept false logging M C
        ⟨proof.shared, proof.links,
          (r.score :: r.prompt, r.output, b proof.slotString), [b opening]⟩
        (KL.Hash.blake false file) file)
      ((KL.Entry.noteOf file).endsWith ". ")).toNat

end Statements
