-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DarkHolds.lean: a property of files goes through maps of results (YieldsFile.map).
-/
import Hide.Twin2.AgainHolds
import Hide.Twin2.StringKnown

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {α β : Type}

theorem YieldsFile.map {law : FileLaw α} {κ : α → β} {Q : Filed β → Prop} (h : YieldsFile law fun f => Q ⟨κ f.result, f.now, f.shut, f.again⟩) :
    YieldsFile (mapFile κ law) Q := by
  intro program hp hidden t r hr
  obtain ⟨one, h1, rfl⟩ := map_support hp
  rw [runI_map] at hr
  obtain ⟨z, hz, rfl⟩ := map_support hr
  exact h one h1 hidden t z hz

end FlashProve.Compiler.Twin2
