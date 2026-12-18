-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnCourtRoutine.lean: definitions and steps under 4 and 5 with judges, where kits, twins, bonds and judges fill their tables by rules of their own. -/
import KL.FinalOwnCourt
import KL.FinalOwnRingRoutine
import KL.FinalOwnJudge
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open Compiler.Joint (Who who)
open scoped ENNReal Classical
namespace Court
variable {J : Court} (x : J.Secrets)
/-- For each judge a routine that meets the rules at its secrets alone. -/
abbrev Routines : Type := ∀ j, Judge.Routine (J.judge j) (J.provider j).plans (x.judge j).2 (x.judge j).1
/-- **Rules of one's own** for kits, twins, bonds and judges. -/
abbrev Rules : Type := Ring.Rules x.kits × Routines x
end Court
end KL.Final
