-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Witnesses.Defs

/-! The page's number of replies is the implementation's. -/

namespace Proofs.Argument
open Statements

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

theorem finalReplyCount_eq (T : Tables files) (contents alone ends) :
    finalReplyCount (T.provers contents alone ends) = min ((contents 0).serves (files.contents 0).schedules.pair) (2 ^ 15) :=
  congrArg (min · _) (Counts.serves_eq ..)

theorem floor_of_passing {T proofs laid once batch X most shared further}
    (ok : KL.Cards.Rooms.passing T proofs laid once batch X most shared false further) : 2 ^ 13 ≤ X.serves T.pair := by
  replace ok := (of_decide_eq_true ok).2
  obtain _ | F := further
  · replace ok := of_decide_eq_true ok
    cases shared
    exacts [KL.Cards.Thin.floor ok, KL.Cards.Thin.Packed.floor ok]
  · exact of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).1).2

theorem floor_of_rooms {contents first} (planned : files.rooms.Planned contents first) :
    2 ^ 13 ≤ (contents 0).serves (files.contents 0).schedules.pair := by
  obtain ⟨total, each⟩ := KL.Final.Rooms.Proof.sizes planned
  exact floor_of_passing (Bool.eq_false_iff.2 total ▸ (each 0).2)

theorem le_finalReplyCount (plans : ProverSetup files) : 2 ^ 13 ≤ finalReplyCount plans.provers := by
  refine le_of_le_of_eq (le_min ?_ (by norm_num)) (finalReplyCount_eq ..).symm
  exact plans.accepted.elim (fun h => (Witnesses.planned_parts h.2).2.2) floor_of_rooms

end Proofs.Argument
