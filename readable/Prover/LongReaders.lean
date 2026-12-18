-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The masks that the prover of long requests in bf16 gives its readers. -/
import Chain.Said
import Direct.Field
import Direct.World
noncomputable section
namespace Readable.Chain
open KL Direct Finset
local notation "𝔽" => Direct.F
variable [M : Far]
/-- The holder's share of arrays on (card, slot of turn i). The totals come behind the turns. -/
def shareOf (holder : Direct.Values) (i : ℕ) (m : Direct.Values) : 𝔽 := ∑ c ∈ range M.cards,
  if i < turns then heldAt holder c (i / steps) fun _ => m [c, 0] else ∑ s ∈ range M.slots, heldAt holder c s fun _ => m [c, s]
variable (future : List ℕ → List ℕ) (numbers : ℕ → ℕ → 𝔽)
/-- The masks on (card, slot), by the notes. -/
def noted (holder first : ℕ) (l : List ℕ) : 𝔽 :=
  let x := future [holder, first + l[1]!, 0]; numbers (2 * x[0]! + 2) (x[1]! + x[2]! * l[0]!)
/-- **The mask** of request r is the total of its shares. -/
def maskShare (name : String) (r : ℕ) : 𝔽 := let n := M.terms.keys.idxOf name + 1; let a l := if l = [r] then 1 else 0
  if name = "number" then ∑ i ∈ range (turns + 1), shareOf a i (noted future numbers n i)
  else shareOf a turns (noted future numbers n 0)
def readerMask (σ : Leaves 𝔽) (_ : List ℕ) : 𝔽 := (["number", "reveal"].map fun name =>
  ∑ r ∈ range clients, σ (ownNumber (M.terms.keys.idxOf name + 1)) [r] * maskShare future numbers name r).sum
end Readable.Chain
