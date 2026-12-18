-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables and constraints of the neurons, and a whole layer. -/
import Protocol.Attention
namespace Readable.Model
open List
open KL.Ten (Half Group)
variable [M : Model] (name : String) (L : Layer)

/-- What each plane of the tiers counts. -/
def stepSizes (stages : List (ℕ × ℕ)) : List ℕ := stages.flatMap fun (bits, step) => (range bits).map fun i => 2 ^ (step + i)
/-- The constant and the coefficients on (left, sign, steps) of the forms a, b and v. A group's curve is a b + v
(KL.Ten.Group.curve): a is the argument less a lag, b a slope, and v a multiple of the argument plus a lift. -/
def curveForms (H : Half) (G : Group) : List ℤ :=
  let sizes := (range H.left).map (fun i => if 2 ^ i ≤ M.settings.sum * G.gate then 2 ^ i else 0) ++ 0 :: stepSizes H.stages
  let form (times : ℤ) (bySteps : List ℤ) (base : ℤ) : List ℤ :=
    let row := sizes.zipWith (fun size c => times * (size / 2 ^ G.cut : ℕ) + c) (replicate H.left 0 ++ bySteps)
    (row[H.left]! + base) :: row.set H.left (-row[H.left]! - row.sum)
  form 1 (G.lag.map (-·)) 0 ++ form 0 G.slope 0 ++ form G.half G.lift G.base
/-- h = curve(gate) x up / 2 ^ shift, rounded, is whole. The table spells the scaled gate g as steps in tiers (stages) and what
is left: unless a tier is full, the next is empty and less than a step is left. A negative g has the bits of -1 - g, turned over.
The curves' forms lie on groups, three and an axis of planes. -/
def activation [Outline] (name : String) (tokens N : Axes) (stages : List (ℕ × ℕ)) (left shift : ℕ) (curves : Axis → P Tensor)
    (times gate up : Tensor) : R (Grid × Atom) := do
  let sizes := stepSizes stages; let store (key : String) (a : Tensor) := stored (name ++ key) a (tokens ++ N)
  let up ← store "u" up
  let t ← table s!"{name}neurons" (N.take 2) tokens.tail [] [N[2]!] N[3]!
    [("left", left), ("sign", 1), ("steps", sizes.length), ("rest", shift)] (align := 8)
  let steps := (stages.map (·.1)).splitLengths (t "steps").bits; let ends := stages.map (·.2) ++ [left]
  for (stage, i) in steps.zipIdx do
    t.zeroProduct (added ((steps.getD (i + 1) [] ++ ((t "left").slice ends[i]! ends[i + 1]!).bits).map (· - t "sign")))
      (added (stage.map (1 - t "sign" - ·)))
  -- The argument is scale x gate, and each group's scale divides 96. A fourth form is the argument x (times + 1) = 96 / scale.
  let form := axis "form" 4; let plane := axis s!"plane{t.table.width - shift}" (1 + t.table.width - shift)
  let argument : List ℤ := (range left).map (2 ^ ·) ++ (-(2 ^ left + sizes.sum : ℕ) : ℤ) :: sizes.map (↑)
  let f ← t.varying (((← mapOf [three] [form] [0, 1, 2]) * (← curves plane)).summed [three] +
    (1 + times) * (← numbers [form, plane] (replicate (3 * plane.size + 1) 0 ++ argument))) form plane
  t.rule (96 * gate - f 3)
  let s : Tensor ← store "s" ((← store "a" (f 0)) * (← store "b" (f 1)) + f 2)
  let h ← store "h" ((s * up + 2 ^ (shift - 1) - t "rest") / (2 ^ shift : ℕ))
  t.whole h 23; pure (t, h)
/-- keep x V, plus what the plain half and the chosen expert add (KL.Ten.ending). -/
def feedForward (V : Tensor) (inner : Inner) : R (Tensor × List Grid) := do
  let (tables, updates) := (← ((halves L).zip inner.inputs).mapM fun ((half, H), x) => do
    let N := neurons L H; let name := s!"{name}/{half}"
    let sums (x : Tensor) (key : String) (inputs : Axes) : R Tensor := do
      let w ← weight (name ++ key)
      pure (if half = "" then (x * w).summed inputs else (inner.chosen * x * w).summed (owner :: expert ++ inputs))
    let gate ← sums x "gate" (features L.code)
    let gate : Tensor ← if half = "" then pure gate else do pure ↑(← store s!"{name}gate_sums" gate N)
    let (t, h) ← activation name tokens N H.stages H.left H.shift
      (fun plane => return ← numbers (N.take 2 ++ [three, plane]) (H.groups.toList.flatMap (curveForms H)))
      (← numbers (N.take 2) (H.groups.toList.map fun G => 96 / G.gate - 1)) gate (← sums x "up" (features L.code))
    pure (t, ← sums ((← numbers (N.take 2) ((range H.groups.size).map H.count)) * h) "down" N)).unzip
  pure (← store s!"{name}/end" (L.keep * V + added updates) channels, tables)

/-- The settings that these pages cover. -/
def supported : Bool :=
  [L.inner, L.outer, M.settings.start].all (fun N => N.less = 0 ∧ N.lower = 0) ∧ L.v.finer = 0 ∧ L.soft.bits = 0 ∧
  L.router.all (·.less = 0) ∧ (halves L).all fun (_, H) => H.own = 0 ∧ H.gates = 0 ∧ H.groups.all (·.long = [])
/-- **A layer**, behind its attention. Returns the next stream, and what this stage and the next three close:
a prescribed table closes ahead of all that its constraints read. -/
def layer (stream : Stream) (A : Attended) : R (Stream × List Closing) := do
  require (supported L) s!"the settings of {name}"
  let out ← weight s!"{name}/o"
  let V ← store s!"{name}/middle" (stream.carry * stream.x + L.weight * (A.o * out).summed queryAxes) channels
  let inner ← innerNorm name L V
  let (V, tables) ← feedForward name L V inner
  let next ← outerNorm name V L.outer
  let weights ← ((layerTensors L).drop 6).mapM fun (key, _) => weight s!"{name}/{key}"
  pure (next, [{ tables := [next.rest] }, { tables },
    { tables := [inner.table], weights }, { tables := stream.hashed ++ A.hashed ++ inner.hashed, weights := [out] }])
end Readable.Model
