-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/CutDraft.lean: laws whose every file has a given property (Yields, Yields.fileI).
-/
import Hide.Twin2.ViewBridge
import Hide.Twin2.SimUnder

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-! ## 2. World I over cut drafts -/

/-- Every file of the law has the property. -/
def Yields (law : FileLaw α) (P : α → Prop) : Prop :=
  ∀ program, law (some program) ≠ 0 → ∀ hidden t r, runI hidden program t (some r) ≠ 0 → P r.1.result

theorem Yields.fileI {law : FileLaw α} {P : α → Prop} (h : Yields law P) {programmed : BitString → Prop} {t : Table} {hidden : Entries} {r : α × Table × Entries}
    (mass : fileI programmed t hidden law (some r) ≠ 0) : P r.1 := by
  obtain ⟨program, hp, mass⟩ := obind_support mass
  obtain ⟨z, hz, mass⟩ := obind_support mass
  have e := pure_mass mass
  split at e
  · obtain rfl := Option.some.inj e
    exact h program hp hidden t z hz
  · cases e

end FlashProve.Compiler.Twin2
