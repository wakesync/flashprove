-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.JudgePrograms
import Proofs.Earlier.Executable
import Proofs.Earlier.FileHash
import Proofs.Earlier.FinalStatements
import Proofs.Earlier.Judges
import Proofs.Earlier.SmallDescriptions

/-! What the programs for judges establish, over the descriptions as parsed. -/

noncomputable section
open scoped Classical
namespace Statements

def Was.judgeProgramRunsValidityChecks : Prop :=
  ∀
    (raw : RawVerifierDescription) (description version kept first)
    (stores : KL.Entry.Judge.keep raw.pin raw.texts raw.certificates
      raw.oneTimeNames raw.batchNames description version = some kept)
    (envelopes : KL.Entry.sealingAll (KL.Entry.Judge.marked version)
      (fileHash kept) kept raw.indexCommitments = some first),
    hashOfStrings raw.texts = raw.pin ∧
    ∃ J : Judge, J.ReadFrom raw.texts ∧ J.description = description ∧
    (J.contents.certificates = raw.certificates ∧
      J.contents.oneTimeNames = raw.oneTimeNames ∧
      J.contents.batchNames = raw.batchNames) ∧
    20 ∈ J.parameters.scores ∧
    ∀ p : J.iop.BatchLayout,
    (J.iop.keyPasses p (raw.key p)).evaluate blake2bHash ∧
    ∀ (C : Commitment) (π : ProofStrings) (given : Option String) log,
      let C' := π.safeguardCommitment
      let mark := KL.Entry.Judge.marked version
      let stored := KL.Entry.holding given log C C' π.shared π.links
        mark (fileHash first) first
      (∀ second ∈ stored, ∀ spec : String,
        ∀ file ∈ KL.Entry.held spec C C' mark
          (fileHash second) second,
        fingerprint spec.toUTF8.toList =
          fingerprint description.toUTF8.toList ∧
        file.papers.terms = J.contents.schedules.terms ∧
        let keyed := (raw.proof p π).2.2
        (J.iop.checkPublished (C, C') keyed).evaluate blake2bHash =
          true ∧
        ∀ log (batch : Bytes),
          KL.Klv.verifyHeld log file batch.toByteArray none =
            J.iop.decisions C (p, raw.key p, { keyed with batch })) ∧
      ∀ served : String, served.toList.head? ≠ some 'J' → ∀ spec h,
        KL.Entry.opening spec log C C' π.shared π.links served h
          first = none ∧
        KL.Entry.split served h first = none ∧
        (∀ D D' build h₁ x h₂ y, KL.Entry.joinSides spec D D' served
          build h first h₁ x h₂ y = none) ∧
        ∀ second ∈ stored, ∀ D D' h' other,
          KL.Entry.held spec D D' served h second = none ∧
          KL.Entry.join spec D D' served h second h' other = none ∧
          KL.Entry.join spec D D' served h' other h second = none

def Was.programValidatesJudgeProverDescription : Prop :=
  ∀ (J : Judge) (texts)
    (read : J.ReadFrom texts)
    (pin proverDescription report)
    (runs : KL.Klp.judged J.contents.certificates
      J.contents.oneTimeNames J.contents.batchNames proverDescription
      pin texts J.description = some report)
    (accepts : report.yes),
    (∃ proverSetup : JudgeProverSetup J,
      proverSetup.description = proverDescription) ∧
    batchesPerCopy J.contents.schedules proverDescription =
      report.serves ∧
    1 ≤ report.links ∧
    AllowsLinks J.contents.schedules proverDescription
      (min report.links (2 ^ 15)) report.serves ∧
    (∃ u v, J.Takes [u, v]) ∧
    proverDescription.signed J.contents.schedules.pair ∧
    ∀ r g, r + 2 ≤ report.links →
      let T := J.contents.schedules
      let opened linking := symbolsOpened
        (listedOneTimeProgram T proverDescription g linking).moves.1 1
      let H := halfOf T g
      opened false + r * opened true + 2 ≤
        if H.code.skip = 0 then H.tail else H.code.skip + 2

end Statements
