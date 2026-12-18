-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchList.lean: a batch as a list of requests with marks, for KL/ArchBatch. Definitions only. -/
import ZKCP.Definitions
noncomputable section
set_option autoImplicit false
namespace CommitAndProve
/-- The requests of one proof in their order, each with its mark. -/
abbrev BatchOf (Request : Type) : Type := List (Request × Bool)
def BatchOf.requests {Request : Type} (batch : BatchOf Request) : List Request := batch.map (·.1)
/-- The marked requests with their places. -/
def BatchOf.marked {Request : Type} (batch : BatchOf Request) : List (Request × ℕ) := (batch.zipIdx.filter (·.1.2)).map fun member => (member.1.1, member.2)
/-- Helper. Each marked client runs its check on its request and its part. Yes if all say yes. -/
def eachMarked {lam : ℕ} {Request Own : Type} (check : Request → Own → OracleAlgorithm lam Bool) : List (Request × ℕ) → List Own → OracleAlgorithm lam Bool
  | [], [] => .pure true
  | member :: rest, own :: others => (check member.1 own).bind fun a => (eachMarked check rest others).bind fun b => .pure (a && b)
  | _, _ => .pure false

end CommitAndProve
