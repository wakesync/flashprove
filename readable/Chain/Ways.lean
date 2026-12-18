-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Readings of states as the descent's ways. -/
import Chain.Reading
import Direct.DescentTerms
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable [Setting] [M : Far]
theorem keeps_readStates : KeepsValue (List.mapM readStates.V) := fun ts h => by
  induction ts with
  | nil => exact .pure ⟨h, fun _ => rfl⟩
  | cons t ts ih =>
    rw [List.mapM_cons, List.forall_mem_cons] at *
    exact (makes_readStates h.1).bind fun _ a => (ih h.2).bind fun _ b => .pure ⟨List.forall_mem_cons.2 ⟨a.1, b.1⟩, fun θ => by
      have := b.2 θ; rw [owed, owed] at *; rw [sumVal, sumVal, a.2, this]⟩
theorem stands_ways [Walk] {I d w r ways} (k : KeepsValue ways) (s : StandsOn I d w r) : StandsOn I { d with ways } w r :=
  ⟨{ s.1 with ways := propext (iff_of_true k keeps_pure) }, { s.2.1 with }, s.2.2⟩
end Readable.Chain
