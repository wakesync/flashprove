-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a batch of long requests in bf16. -/
import Chain.Computes
noncomputable section
namespace Readable.Direct
open Readable.Chain
namespace Dy
open Bfloat List Chain
variable [Setting] [M : Far] {ω : World}
/-- The tables hold the weights, meet all constraints and serve the readers. -/
structure Fills (Q : Readable.Seating.V) (y : Shelves × List Step.V × Sites.V) (σ : KL.Leaves Direct.F) (θ : Tabs Direct.F) : Prop where
  (hold : y.1.Hold (σ KL.wts) (σ KL.guardWts) θ) (implied : Implied y.2.1 (up y.2.2.named θ))
  filled : Filled (largest (y.1.map (·.1) ++ (pairing y.2.1).map (·.2.1.number)) + 1) y.2.2.all y.2.2.named
    ((y.1.filter (·.2.1.stack ≠ 0)).map (·.1)) (plansOf y.2.1) θ
  pairs : let P := pairsAt y.2.1 (up y.2.2.named θ); P.Tame ∧ P.Even ∧ P.Tabled
  said : ∀ o ∈ outputs (plansOf y.2.1), ∀ a, Rolled Q (σ 14) a → Chain.Said o.toP θ a
omit M
/-- At run time the seating has its meaning over the prime. -/
local instance (priority := high) seatingOverPrime : Sem Seating Readable.Seating.V := .of _
@[denD] theorem den_fills [Far] {a : Seating × Shelves × List Readable.Chain.Step × Bfloat.Sites} {b} :
    den ω a b → den ω (hint "tables" a) (V.ghost (Mind.tablesBy (Fills b.1 b.2))) := fun _ => den_hint
end Readable.Direct.Dy
