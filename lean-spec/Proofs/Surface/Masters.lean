-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Masters

/-! Short definitions of the page that equal the implementation's. -/

namespace Proofs.Surface
open Statements

theorem queryBound_eq (T : KL.Klv.Papers) : queryBound T = KL.Klv.tier T.pair := rfl

theorem full_iff {V} (E : SameWeightsVerifierDescription V) : MasterComparison.Full (some E) ↔ !E.contents.alone := .rfl

end Proofs.Surface
