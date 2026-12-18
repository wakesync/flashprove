-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The family ints: attention, dense neurons, and one expert whose share scales its input (KL.Sized). -/
import Protocol.Hiding.Blocks
namespace Readable.Menu.Integer
open List Model
variable [M : Outline] [Reach]

def axles : P Axles := return ⟨"ints", "", ← bounded "query" 16, [← bounded "head0" 8, axis "head1" 2, axis "head2" 2],
  [← bounded "expert0" (512 / (4 * M.cards)), axis "expert1" 4]⟩
def dense (layer : String) : P Axes := return (← inParts "n0" (2 ^ 15) 128 s!"{layer}/dense") ++ inGroup
def routed : P Axes := return (← inParts "routed0" (2 ^ 13) 128) ++ inGroup
def declared (i : ℕ) : P (List Shape) := do (← axles).declared s!"layer{i}" (← dense s!"layer{i}") (← routed) []

/-- The one-hot of the first expert with the largest logit. -/
def choose (x : Site) (logits best : Tensor) : R Tensor := do
  let E := share :: x.experts; let number : Tensor ← counting E
  let choice ← x.words "choice" E [("gap", 50), ("hot", 1)]
  choice.zeroProduct (choice "hot") (choice "gap")
  rule ((choice "hot").summed E - 1)
  rule (512 * (best - logits) + number - (number * choice "hot").summed E - choice "gap") choice.sized
  pure ((choice "hot").rename [share] [owner])
def leave (x : Site) (V : Tensor) (norm : ℕ) (into : Stream) : R Stream := do
  let (into, ints, _) ← x.outerNorm V (KL.Llama.outer norm) into; pure { into with ints }
/-- A layer turns q and k if its word says so. -/
def turning (x : Site) : P (Tensor × Tensor × Tensor) := do
  let turns ← x.word "turns"; pure (turns * (← inSlot x.cos), turns * (← inSlot x.sin), 1 - turns)
def cellFields (exp : KL.Ints.Cells) (gap : ℕ) := [("gap", gap), ("code", exp.size), ("top", 1), ("gates", exp.gates.length)]
def heads (exp : KL.Ints.Cells) (x : Site) (input : Tensor) : R Tensor := do
  require (exp.direct ∧ exp.rule.length ≤ exp.size + exp.pins ∧ exp.coarse ≠ [] ∧ exp.high ≠ []) "the cells of exp"
  let (cos, sin, still) ← turning x
  let (qkv, _) ← x.project input (cos + still) sin 24 (fun _ y => pure y) |>.run []
  x.attend qkv (cellFields exp 36) (2 ^ exp.cell * exp.units.length)
    (fun t => do let (gap, coarse, fine) ← cells t exp; pure ⟨gap, coarse, fine, t "top", (t "gap").bits.getLast!⟩)
    fun products => return (← x.word "boost") * products
variable (heads : Site → Tensor → R Tensor)
def block (x : Site) (before into : Stream) : R Stream := do
  let D := M.channels; let N ← dense x.layer; let N' ← routed; let o ← heads x (← x.m.own before.features)
  let V ← x.store "middle" ((← x.m.own before.ints) * (← x.m.own before.x) +
    (← x.word "weight") * (o * (← x.weight "o")).summed x.queries) D
  let (plain, scaled, chosen) ← x.innerNorm V KL.Llama.inner 8 choose
  let (h, h') := x.halves plain scaled chosen N N' (N'.take 2)
  let V ← x.store "end" ((← x.word "keep") * V + ((← x.word "counts" (N.take 2)) * (← h) * (← x.weight "down")).summed N +
    (chosen * ((← x.word "routed_counts" (N'.take 2)) * (← h')) * (← x.weight "routed_down")).summed (owner :: x.experts ++ N')) D
  leave x V 2 into
def family (C : Common) : P Family := do
  let x ← (← axles).site C (allSpans :: pos :: coordinate)
  pure ⟨x.m, x.forms, x.headForm, fun given into => do leave x (← x.m.own given) 0 into,
    fun i before into => do block heads (← x.kind "block" s!"layer{i}") before into⟩
end Readable.Menu.Integer
