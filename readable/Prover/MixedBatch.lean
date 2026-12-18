-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a batch with all kinds. -/
import Mixed.RunTwins
import Mixed.Computes
noncomputable section
namespace Readable.Direct.Dy.Ho
open Readable.Bfloat Bfloat List Direct.Ho
variable [Setting] [M : Readable.Mixed] {ω : World} (Q : Readable.Seating.V)
/-- As in bf16, and the tables fit their houses. -/
def Fulfils (y : Shelves × List Plan.V × Sites.V) (σ : KL.Leaves Direct.F) (θ : Tabs Direct.F) : Prop :=
  Dy.Fulfils Q y σ θ ∧ Mixed.Homes y.2.2.all (Readable.Mixed.weightsIn (σ KL.wts)) (up y.2.2.named θ)
theorem den_tables : den ω (@hint (Shelves × List Plan × Bfloat.Sites) "tables") fun y => V.ghost (Mind.tablesBy (Fulfils Q y)) :=
  fun _ _ _ _ _ => den_hint
end Readable.Direct.Dy.Ho
