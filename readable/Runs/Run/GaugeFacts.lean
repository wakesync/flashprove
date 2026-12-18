-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Long loops of the gauge go in runs. -/
import Run.Far
import Run.GaugeCopies
namespace Readable.Kernel.Gauged
open Gauge
deriving instance Inhabited for Tensor.V, Seating.V, Gauge.Menu.Common.V, Gauge.Menu.Site.V, Gauge.Menu.Far.Piece.V
abbrev All := StateT Descent.V (StateT Stages.V (StateT Binary.V (StateT QueryState.V (StateT IndexState.V (StateT Oracles.V V)))))
def OnWords : Prop := @List.forM All _ Words = inRuns
def OnTensors : Prop := @List.forM All _ Tensor.V = inRuns
def OnTrees : Prop := @List.forM All _ (Products.V × Products.V × (Products.V → All Unit)) = inRuns
def OnPieces : Prop := @List.mapM (StateT Relation.V V) _ Gauge.Menu.Far.Piece.V (Tensor.V × Tensor.V × Tensor.V) = byPlace
theorem onWords : OnWords := inRuns_eq
theorem onTensors : OnTensors := inRuns_eq
theorem onTrees : OnTrees := inRuns_eq
theorem onPieces : OnPieces := byPlace_eq
end Readable.Kernel.Gauged
