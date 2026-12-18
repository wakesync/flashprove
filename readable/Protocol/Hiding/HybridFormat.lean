-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of the hybrid family's weights (functions/super/FUNCTION.md). -/
import Protocol.Hiding.Facts
import Protocol.Hiding.Cuts
namespace Readable.Menu.Hybrid
open List Model Format
variable [M : Outline] [B : Bounds]

/-- Bounds on the lengths of lines, for so many entries of these axes. A line on more inputs is shorter. -/
def longestLine : List (String × ℕ × Axes × ℕ) :=
  ["step", "x", "bc", "z", "q", "shared_up"].map (·, 3680, D, 4096) ++ ["k", "v"].map (·, 64 * 32896, D, 4096) ++
  [("router", 260800, D, 4096), ("latent", 23000, D, 4096), ("wide_out", 9955842, [B.group], 8), ("out", 2 ^ 18, [B.group], 8),
    ("o", 2 ^ 18, queries, 96), ("shared_down", 196608, sharedNeurons, 5376), ("grade", 389, [], 1), ("down", 4100, [], 1),
    ("routed_out", 2 ^ 17, [], 1)]
/-- **A layer's weights**, each with the number of axes of its lines. -/
def format (layer : String) (weights : List (String × Atom × ℕ)) : G Unit := do
  let weight (key : String) : Tensor := (weights.lookup key).get!.1
  for (key, w, n) in weights do
    let squares (n : ℕ) := (w * w : Tensor).summed (w.axes.rtake n); inRange w
    if key.endsWith "_keep" then Format.rule (w - Tensor.fix w w.sized 0)
    for (bound, inputs, usual) in longestLine.lookup key do
      let scale := if key = "shared_down" then weight "shared_down_scale" else 1; let most := bound ^ 2 * usual
      notNegative (← confinedTo w.sized (most - (← Menu.entries inputs) * squares n * scale * scale)) (2 ^ most.size)
    if key = "up" then
      let most := (← isOn s!"{layer}/super/two_bytes") * 979 ^ 2 + (← isOn s!"{layer}/super/three_bytes") * 845 ^ 2
      notNegative (← confinedTo w.sized (most - squares (n + 1))) (2 ^ 21)
    -- The sizes of a filter's taps have a bounded total.
    for bound in [("x_taps", 30400), ("bc_taps", 30720)].lookup key do
      let sizes ← number w.sized 32896; Format.rule (sizes * sizes - w * w); Format.between (sizes.summed [tap]) 0 bound
  -- The skip over the gain fits its planes at every level from the floor on.
  let floor := (weights.lookup "floor").get!.1; let limb := axis "limb4" 4; let bits ← limbs limb floor.sized 1
  Format.rule (floor - (↑(← numbers [limb] [1, 2, 4, 8]) * bits).summed [limb])
  let most := (range 4).foldl (fun x i => x * (1 + (2 ^ 2 ^ i - 1 : ℕ) * bits.fix [limb] i)) 1 * 32735
  for room in [most + weight "skip", most - weight "skip"] do notNegative (← confinedTo floor.sized room) (2 ^ 25)
/-- The latent row's bytes follow the kind, and there are as many experts as picks. Long requests take a group for each card. -/
def switches (layer : String) (far : Bool) : G Unit := do
  let on (kind : String) := isOn s!"{layer}/super/{kind}"; let byte ← byte layer
  holds ((← liveOn byte) - (← on "two_bytes") * ↑(← marking (bare [byte]) (· < 2)) - (← on "three_bytes"))
  if far then holds ((← on "state_space") * ((← Menu.entries [B.group]) - M.cards))
  notNegative ((← on "experts") * ((← Menu.entries expertAxes) - (← Menu.entries [B.pick]))) 512
end Readable.Menu.Hybrid
