-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionChecks
import Statements.Code.DescriptionTools
set_option autoImplicit false
namespace Statements
variable [intake : KL.Final.Intake]

/-! **The summary of the first length variant.** Of a description that isn't read from files it has only what `checkBeside` reads. -/
def firstSummary (d : VerifierDescription) (data : ProverDescription) :
    Option KL.Klp.Rooms.Line :=
  bif intake.door.lets True then d.parsed.map fun F =>
    let T := (F 0).schedules
    let X := KL.Klp.Rooms.wide (data.programs 0)
    ⟨[], [], [], T.terms, 0, 2 ^ 15, none, none, KL.Klp.Rooms.stack T X false,
      KL.Klp.Rooms.stack T X true, none, ([], false, {}), none, 0⟩
  else (d.raw 0).summary (data.programs 0) false

/-! **The check of random tails on one commitment.** For a list of verifier and prover descriptions, each with a number of links, the check computes the summary of each first length variant (`RawVerifierDescription.summary`) and runs the validity check for co-committed batch provers that share the commitment to weights. Informally, it tests that all have the same commitment format for it, and that its random tails suffice for everything that they open. -/
def checkBeside
    (coServices : List (VerifierDescription × ProverDescription × ℕ)) : Bool :=
  (coServices.mapM fun x : VerifierDescription × ProverDescription × ℕ =>
    (firstSummary x.1 x.2.1).map (·, x.2.2)).any
      KL.Klp.Rooms.beside

/-! **The written forms behind the commit-key labels.** This program gives the written form for each secret of length variant $0$ (`writtenForm`), or the empty string if the description doesn't parse. -/
def writtenForms (description : VerifierDescription) (ofSafeguard : Bool) : Bytes :=
  description.parsed.elim [] fun F => writtenForm (F 0).toFiles ofSafeguard

/-! **The check of descriptions on one commitment.** This program tests that descriptions have the same written form (`writtenForms`) and the same title (`partTitle`) for the weights, and that the random tails of one commitment to weights suffice for all (`checkBeside`). -/
def checkShared
    (services : List (VerifierDescription × ProverDescription × ℕ)) : Bool :=
  let title (d : VerifierDescription) := d.parsed.map fun F =>
    (d.raw 0).statement.map (partTitle (F 0).toFiles false)
  checkBeside services && services.all fun x => services.all fun y =>
    writtenForms x.1 false = writtenForms y.1 false ∧
      title x.1 = title y.1

/-! **The validity checker of FlashProve.** This is the validity checker (`ValidityChecker`) whose entries are the definitions of the same names, and whose commit part is `commitPartOf`. -/
abbrev flashProveChecker : ValidityChecker :=
  { checkVerifierDescription, coversKeys, CommitPart := _, commitPart := commitPartOf
    VerifierDescription, ProverDescription, checkProverDescription,
    checkShared, publishedSeparators }

end Statements
