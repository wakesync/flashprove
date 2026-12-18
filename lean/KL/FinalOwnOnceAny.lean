-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnOnceAny.lean: told commitments over any setups, with one choice of secrets for all proofs of a run. After KL/FinalOwnOnce. -/
import KL.FinalAnyRoots
import KL.FinalOwnOnce
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- A vector, with the layout by which these files read it. -/
def Picked.laidOut (picked : Picked) (guard : Bool) (secret : Rows) : Bytes × Rows := (reading picked.files.schedules picked.files.layout guard, secret)
end KL.Final
