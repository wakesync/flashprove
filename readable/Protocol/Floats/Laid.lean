-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where the tensors of the function in bf16 lie in the committed matrix. -/
import Protocol.Laid
import Protocol.Floats.Shape
namespace Readable.Bfloat
open KL List Model
variable [M : Bfloat] (words : ℕ → List (String × List Spec.Ix)) (more : List (String × List ℕ))
  (oracles : List (String × List Shape))

/-- The function's names and indices, with the limb last, given the tensors of each layer and more of the whole. -/
def weightNames : List (String × Spec.Nm × List ℕ) := let lines := volume embeddingLines; let width := M.frame.width
  let named (before : String) (i : ℕ) (q : String × List ℕ) := (before ++ q.1, ⟨.weight, i, q.1⟩, q.2 ++ [4])
  ([("embedding/lines", [lines, width]), ("head/lines", [lines, width]), ("head/unused", [lines]), ("last/numbers", [2, 4]),
    ("last/gain", [width])] ++ more).map (named "" 0) ++
  (range layers).flatMap fun i => (words i).map fun q => named s!"layer{i}/" i (q.1, q.2.map (·.top + 1))
def spots := spotsOf (weightNames words more) oracles (layout oracles) [4]
/-- The names in the key's files. -/
def filed (q : String × Spot) : String := let key := q.2.name.key
  let neurons := key ∈ ["gate", "routed_gate", "latent_out"] ∨ key.endsWith "up" ∨ key.endsWith "down"
  if key = q.1 ∨ oracles.getLast!.2.any (·.name = q.1) then q.1
  else s!"layer{q.2.name.layer}/{if neurons then "mlp" else "rest"}/{key}"
def laid : List Bridge.Entry :=
  (((spots words more oracles).map fun q => (filed oracles q, q.2)).sortBy (·.1 ≤ ·.1)).map
    (·.2.entry M.cards (M.rowLength / 4 / M.cards))
def laidOut : Bridge.Layout := ⟨[], [laid words more oracles ++ guardLaid]⟩
end Readable.Bfloat
