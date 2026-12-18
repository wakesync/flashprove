-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Prover/Descent modulo the prime of a late claim. -/
import Modular.Twins.DescentTypes
noncomputable section
namespace Readable.Direct.Mod
variable [Setting] {ω : World}
/-- The unknown operands of a summand, by number. -/
abbrev Operands := ℕ → Tabs F → Values
/-- The prover computes operands from its tables and weights. -/
def V.operands (y : ℕ → Operands) : V Unit := V.ghost fun m => m.operands fun n i h => y n i (m.get "table" · h)
def _root_.Readable.Direct.Mod.Move.V.operands (m : Move.V) : Operands :=
  fun j θ is => (m.masked[j]!).1.val θ m.masked[j]!.2 (assign 0 (m.masked[j]!.2.zip is))
@[denM] theorem den_moves {a : List Move} {b} : den ω a b →
    den ω (hint "moves" a) (V.operands fun n => b[n]?.elim 0 (·.operands)) := fun _ => den_hint
end Readable.Direct.Mod
