-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeysOnceBrought.lean: statement 22 for any keys, under keys for batch and one-time files. -/
import KL.FinalAnyKeysBrought
import KL.FinalOnceAny
noncomputable section
namespace KL.Final.Keys.Once
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {Name : Type} (keys : Keys Name)
/-- The files of a key, in the form that a seal asks. -/
abbrev Brings := {brought : keys.Brought // brought.files.FormedOnce ∧ brought.files.Unlisted}
end KL.Final.Keys.Once
