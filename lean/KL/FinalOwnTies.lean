-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnTies.lean: with routines, the commitments of 6 are those of 1; a team from each crew. -/
import KL.FinalOwn
import KL.FinalOwnKitsRoutine
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped Classical
namespace Beside
variable {J : Beside}
/-- Each crew gives a team. Where each kit has a safeguard's commitment of its own, routines fit if the picked rooms fit. -/
theorem someTeam (weights : J.Weights) : (J.Crew weights → Nonempty (J.Team weights)) ∧ (J.guardOf.Injective → ∀ safeguards (routines : Routines (secrets safeguards weights)),
    (∀ kit, (J.site kit).provider.PicksBy (routines kit)) → routines.Fit) :=
  ⟨fun c => let ⟨r, fit, _⟩ := (routines_areTables (J := J.runBy c.others) _).2 _ c.tied; ⟨⟨_, _, r, fit⟩⟩, fun own g r picks i =>
    ⟨picks i, weights.2 i, fun s => congrArg (fun j => ((r j).tables.load s (secrets g weights j)).2.1) (own (J.keeps _)).symm⟩⟩
end Beside
end KL.Final
