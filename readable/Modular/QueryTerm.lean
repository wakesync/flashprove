-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What deferred terms mean. -/
import Modular.Twins.QueryTerm
import Modular.Logic
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open Finset
local notation "𝔽" => Mod.F
variable [Setting]

/-- **The value of a deferred term.** -/
def QueryTerm.V.val (x : QueryTerm.V) (q : Queries.V) : 𝔽 := overAll x.shape fun i =>
  x.weight i * x.apart.elim 1 (· [x.offset i]) * x.table [x.row i, q.digit (x.offset i) % q.g]
structure QueryTerm.V.Fits (x : QueryTerm.V) (q : Queries.V) : Prop where
  plain : x.paged = none
  inside : ∀ i, List.Forall₂ (· < ·) i x.shape → x.offset i < q.n ∧ x.row i < x.table.shape.head!
end Readable.Direct.Mod
