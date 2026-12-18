-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's definitions under a schedule's numbers, by which klv takes a circuit of the text. Untrusted. -/
import Direct.CircuitCompiled
import KL.KeptText
namespace Readable
open KL KL.Tape
/-- Inputs go by their places, listed arrays by their entries. -/
def Circuit.regroup (x : Circuit) (P : Program) (part : KL.Part) (given : List (ℕ × Main.Given)) : Option (List Claim) := do
  let (src, theirs) ← (part.laws.flatMap (·.gives.debts)).findSome? fun | .follows src [] needs gives => (aim needs gives).map fun _ => (src, needs) | _ => none
  let needs := x.needs (P.handed x); let n := x.inputs.length
  let all := (needs.take n).filterMap unequal ++ (lines needs.reverse {x.outputs} []).map fun d => (d.id, d.params, d.body)
  let fed (l : List Claim) := (l.take n).flatMap (ids ·.terms.tail)
  let listed := P.data.filterMap fun (i, shape, y) => (src.find? fun q => part.data.lookup q.2 = tops shape ∧ given.lookup q.2 == y).map (i, ·.1)
  let new := Std.HashMap.ofList ((fed needs).zip (fed theirs) ++ listed ++ all.mapIdx fun k q => (q.1, 2 ^ 50 + k))
  pure (all.map fun q => (equal (leaf q.1 q.2.1) q.2.2).reid fun i => new.getD i i)
end Readable
