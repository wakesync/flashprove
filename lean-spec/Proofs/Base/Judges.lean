-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Judges

/-! The parts of a judge's validity checks. -/

namespace Statements.Judge
variable (J : Judge)

theorem accepted : ((KL.Says.Judging.ofText J.description).ahead J.contents.schedules J.contents.layout J.contents.oneTimeNames
    J.contents.batchNames J.description J.contents.certificates ()).isSome := by
  obtain ⟨k, a, b, -⟩ := J.valid; rw [← a, ← b]; exact k.accepted

theorem listed : KL.Final.PublicFiles.Listed ⟨J.contents, none, false⟩ (KL.Bridge.indexTied J.contents.schedules) := by
  obtain ⟨k, a, -⟩ := J.valid; rw [← a]; exact k.listed

theorem formed : KL.Final.Judge.FormedOnce ⟨J.contents, J.description, J.accepted, J.listed⟩ := by
  obtain ⟨F, d, ⟨k, rfl, rfl, c⟩⟩ := J; exact c

end Statements.Judge
