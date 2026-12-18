-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What steps 1 and 2 leave. -/
import Chain.Nets
import Direct.Oracles
noncomputable section
namespace Readable.Chain
open Direct
twin_structure OnCells
variable [Setting] [M : Far] (x : OnCells.V)
structure OnCells.V.Fine (s : State) : Prop where
  (U : x.U.entry = id ∧ Even x.U.key ∧ x.U.shape = [page] ∧ s.Fixed x.U.key) (limbs : ∀ l, (x.limbs l).val < 2 ^ 42)
/-- What U has to be. -/
def OnCells.V.fold (T : Tiling) (P : Pairs) : ℕ → Direct.F := T.fold 3 x.onRows (P.us T x.limbs · ·)
def OnCells.V.Right (T : Tiling) (P : Pairs) (μ : Meanings) : Prop := ∀ p < page, x.U.at μ 1 [p] = x.fold T P p
theorem OnCells.V.Fine.key {x : OnCells.V} {s} (h : x.Fine s) : Even x.U.key ∧ s.Fixed x.U.key := ⟨h.U.2.1, h.U.2.2.2⟩
end Readable.Chain
