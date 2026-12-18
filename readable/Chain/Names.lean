-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The names of a layer of long requests are distinct. -/
import Chain.Attend
import Chain.Heads
namespace Readable.Direct.Dy
open List Readable.Chain
theorem timed_layer [M : Readable.Far] (i) : Timed Vacant when (farNames i ++ (blockNames i ++ [])) (3 * i + 4) := by
  let k (t : Bool) := keysOf (@farNames { sizeless with setting := { g := 0, total := t }, piece := 0 } 0 ++ @blockNames
      sizeless 0)
  rw [show _ ++ _ = named i (k isTotal) by
    simp only [k, farNames, blockNames, routeNames, gatedNames, named, keysOf, map_append, append_nil]
    obtain ⟨⟨_, _ | _, _⟩, _⟩ := M <;> rfl]
  cases isTotal <;> exact timed_far _ 4
end Readable.Direct.Dy
