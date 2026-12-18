-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Soundness of a finished program. -/
import Direct.Adequate
import Direct.Opens
namespace Readable.Program
open KL Direct
variable (P : Program)
def script : Script :=
  { steps := #[], tosses := #[], covers := #[], notes := #[], revealed := [], foretold _ := none, leaves := 0, counts := {}, kinds := [], positions := 0, fed := #[]
    delegated := none, checks := ⟨P.checks⟩, data := ⟨P.data⟩, drawn := ⟨P.drawn⟩, indexSteps := ⟨P.index.elim [] (·.2)⟩ }
/-- **The steps enforce the goal** on these arrays. -/
def Enforces [Setting] (result : List ℕ) (goal : List Values → (Holder → Prop) → Prop) : Prop :=
  ∀ D σ ρ, Public P.script D σ → Enforced Setting.ground (Reached P.script result goal) P.whole P.tosses 0 D σ ρ
end Readable.Program
