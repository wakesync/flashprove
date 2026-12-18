-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixing
import Statements.Code.FlashProveGroupRule
import Statements.Code.FlashProvePieces
import Statements.Code.JudgePrograms
import Statements.Code.MasterService
import Statements.Code.Slots
import Statements.Code.Earlier.PlainSlots
import Statements.Code.Earlier.PublishedRooms
import Mathlib.Data.Set.Insert
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Nat
set_option autoImplicit false
open scoped ENNReal Classical
namespace Statements

/-! **The client tools of FlashProve.** These are the client tools (`VerifierTools`) with these entries. -/
abbrev verifierTools : VerifierTools where
  cutRequest := cutRequest
  aggregateScoreTest := aggregateScoreTest

/-! **The explicit verifiers of FlashProve with requests by slot.** There is one explicit verifier with requests by slot (`SlotVerifier`) for each published protocol. -/
def explicitSlotVerifier (files : AuxiliaryFiles) :
    Published → SlotVerifier :=
  fun name => Readable.verifierOf name.rooms.2 files.circuits

end Statements
