-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.CardsSays
import Proofs.Earlier.Lengths

/-! The page's conditions on lengths are the implementation's. -/

namespace Proofs.Surface
open Statements

theorem forManyPositions_eq : forManyPositions = KL.Ends.Lineup.lengthy := rfl

theorem nameEnding_iff {U V : KL.Ends.Lineup} : longContextSuffix U = longContextSuffix V ↔ U.afar = V.afar := by
  cases U <;> cases V <;> simp [longContextSuffix, KL.Ends.Lineup.afar]

end Proofs.Surface
