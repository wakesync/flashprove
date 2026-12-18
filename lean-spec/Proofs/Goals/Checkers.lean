-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.Checkers
import Proofs.Earlier.FileHash
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

def Goal.summariesGiveVerifierDescription : Prop :=
  ∀ (n : ℕ)
    (raw : Fin (n + 1) → RawVerifierDescription)
    (variants : Fin (n + 1) → ParsedVerifierDescription)
    (read : ∀ i, (raw i).ReadAs ((variants i).variant 0))
    (summaries : Fin (n + 1) → KL.Klp.Rooms.Line)
    (runs : ∀ i, ∃ proverDescription isPartial,
      summaries i ∈ (raw i).summary proverDescription isPartial)
    (agree : KL.Klp.Rooms.alike (.ofFn summaries))
    (noCollision :
      let common i := KL.Klp.Rooms.write (KL.Klp.Rooms.ground
        ((variants i).contents 0).schedules
        ((variants i).contents 0).layout
        (((variants i).settings 0).map (·.1)))
      ∀ i, fileHash (common i) =
        fileHash (common 0) → common i = common 0)
    (apart : Set.InjOn writtenHash
      {x | ∃ i, let T := ((variants i).contents 0).schedules
        x = KL.Bridge.indexBytes T ∨ x.toByteArray ∈ KL.Bridge.dataOf T}),
    ∃ verifierDescription : ParsedVerifierDescription,
      verifierDescription.last = n ∧
      ∀ i, (raw i).ReadAs (verifierDescription.variant (.ofNat _ i))

def Goal.programValidatesProverDescription : Prop :=
  ∀ {models}
    (verifierDescription : ParsedVerifierDescription models)
    (one : verifierDescription.last = 0)
    (raw : RawVerifierDescription)
    (read : raw.ReadAs (verifierDescription.variant 0))
    (proverDescription : KL.Klv.Scrolls) (tensors : Bool)
    (report : KL.Klp.Report)
    (runs : report ∈ KL.Klp.checks raw.certificates raw.oneTimeNames
      raw.batchNames proverDescription tensors raw.statement raw.tokens
      raw.pin
      raw.texts)
    (yes : report.yes),
    let F := verifierDescription.variant 0
    F.Planned proverDescription ∧ True ∧
      verifierDescription.Usable proverDescription report.serves
        report.links ∧
      report.most = queryBound F.schedules ∧
    proverDescription.signed F.schedules.pair ∧
    (tensors → verifierDescription.FixNothing ∧
      (F.layout.lineup matches .menu .. ∨
        KL.Bridge.pairOnto F.schedules F.layout = []))

def Goal.summariesGiveProverDescription : Prop :=
  ∀
    (verifierDescription : ParsedVerifierDescription)
    (raw : Fin (verifierDescription.last + 1) → RawVerifierDescription)
    (read : ∀ i, (raw i).ReadAs (verifierDescription.variant i))
    (proverDescription : ParsedProverDescription verifierDescription)
    (isPartial : Fin (verifierDescription.last + 1) → Bool)
    (summaries : Fin (verifierDescription.last + 1) → KL.Klp.Rooms.Line)
    (runs : ∀ i,
      summaries i ∈ (raw i).summary (proverDescription i) (isPartial i))
    (agree : KL.Klp.Rooms.alike (.ofFn summaries) ∧
      KL.Klp.Rooms.fit (.ofFn summaries)),
    let T i := (verifierDescription.contents i).schedules
    let sized i := withCommonTape (proverDescription i)
    verifierDescription.rooms.Planned sized isPartial ∧
    verifierDescription.Usable (sized 0) (summaries 0).serves
      (summaries 0).links ∧
    (∀ i, (sized i).signed (T i).pair) ∧
    ∀ i, let L := (verifierDescription.contents i).layout
      (L.lineup matches .menu .. ∨ KL.Bridge.pairOnto (T i) L = []) ∧
      (∃ j, (T j).terms = (T i).terms ∧ isPartial j = false) ∧
      ∀ j, (T j).terms = (T i).terms → isPartial j = isPartial i →
        j = i

end Statements
