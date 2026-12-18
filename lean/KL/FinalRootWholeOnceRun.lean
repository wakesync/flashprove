-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWholeOnceRun.lean: when the programs accept, the premises of statement 6 under a root hold, for one setup and for one set of rooms. -/
import KL.FinalRootWholeOnce
import KL.FinalRootOnceExit
import KL.FinalOnceRun
namespace KL.Final
open KL.Klv KL.Main KL.Bond FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {twinPin : ByteArray} {twinTexts : Sources} {certificates : Run.Proofs} {twinPlans : Scrolls}
theorem Once.Proof.rooted {setup : Setup} (formed : setup.FormedOnce) {told own files stamp B} (read : papers twinTexts = .ok (B, true)) (passed : Once.TwinPassed setup twinPin twinTexts certificates told own files stamp 0) :
    let root := rootOf B (laidOf twinTexts).1 certificates; TwinFormed setup root ∧ TakesRoot setup root ∧ ListsAll setup root := by
  obtain ⟨root, ⟨-, d, e, x, y, -⟩, takes, -, exit⟩ := passed
  obtain rfl : B = root.papers := (Prod.mk.inj (Except.ok.inj (read.symm.trans d))).1
  rw [← e]; exact ⟨Final.Proof.twinFormed formed takes ⟨y, by rw [x]⟩, takes, .inl (exit.1 rfl)⟩
end KL.Final
