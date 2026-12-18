-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a batch in bf16. -/
import Floats.ExactTwins
import Prover.Floats
import Prover.Batch
import Floats.Booking
import Dyadic.Twins.Order
import Dyadic.Twins.Copy
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat List
variable [Setting] [M : Bfloat] {ω : World} (Q : Readable.Seating.V)
abbrev Shelves := List (ℕ × Kept × List Model.Shape)
/-- The oracles have the bits of the weights w and of the safeguard g. -/
def Shelves.Hold (kept : Shelves) (w g : Direct.Values) (θ : Tabs Direct.F) : Prop :=
  ∀ q ∈ kept, θ q.1 = bitsOnly (fun _ => Bfloat.stocked w g (q.2.2, q.2.1)) 0
/-- The tables hold these, meet all constraints and serve the readers. -/
def Fulfils (y : Shelves × List Plan.V × Sites.V) (σ : KL.Leaves Direct.F) (θ : Tabs Direct.F) : Prop := y.1.Hold (σ KL.wts)
    (σ KL.guardWts) θ ∧
  Filled (largest (y.1.map (·.1)) + 1) y.2.2.all y.2.2.named ((y.1.filter (·.2.1.stack ≠ 0)).map (·.1)) y.2.1 θ ∧
  ∀ o ∈ outputs y.2.1, ∀ own a, Readable.Model.Output.fits.V Q o.toP own → Rolled Q (σ 14) a → o.toP.Told Q θ a
theorem den_tables : den ω (@hint (Shelves × List Plan × Bfloat.Sites) "tables") fun y => V.ghost (Mind.tablesBy (Fulfils Q y)) :=
  fun _ _ _ _ _ => den_hint
end Readable.Direct.Dy
