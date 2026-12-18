-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.ArgumentCalls
import Proofs.Extra.JudgeCalls

theorem Proved.executableRunsJudgedArgument : delta% Statements.Goal.executableRunsJudgedArgument :=
  Proofs.Calls.judged_of fun judge s name build logging D π batches requests answers m =>
    let ⟨J, a, _, b, _⟩ := Proved.executableJudgeCallsAreRight.1 judge s name build logging D π batches requests answers m; ⟨J, a, b⟩
