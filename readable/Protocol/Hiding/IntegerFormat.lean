-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of the integer families: every text has a proof under words and weights that keep it
(functions/ints/FUNCTION.md). -/
import Protocol.Hiding.Facts
namespace Readable.Menu
open List Model Format
open KL.Ten (Coding)

/-- A layer, or the start, of the family ints or wide. Its bounds hold where the switch is on. -/
structure Scope where
  (place family switch : String)
  /-- The axes of its words by key, its weights in their order, its queries with their coordinates, and axes with bounds. -/
  (axesOf : String → Axes := fun _ => []) (weights : List (String × Atom) := []) (queries bounds : Axes := [])
  /-- The longest request. -/
  longest : ℕ
namespace Scope
variable [M : Outline] (m : Scope)
def routed : Scope := { m with switch := s!"{m.place}/{m.family}/experts" }
def halves : List (String × Scope) := [("", m), ("routed_", m.routed)]
/-- Words that are multiplied much are read through copies. -/
def word (key : String) : G Tensor := do
  let name := s!"{m.place}/{m.family}/{key}"; let x ← fitted name (m.axesOf key)
  if key ∈ ["q", "k", "silu", "routed_silu"] ∨ key.endsWith "_weights" ∨ key.endsWith "_least" then copyOfWords name x
  else pure x
def atMost := Menu.atMost m.switch m.bounds
def holds (a : Tensor) : G Unit := do Menu.holds (← confinedTo m.bounds ((← isOn m.switch) * a))
/-- Bounds on the root of the width and on half of it; on the sums of lines, and on scores. -/
def wide : P Tensor := fitted "model/wide" []
def halfRoot : P Tensor := fitted "model/half_root" []
def sums : ℕ := 7900000
def scores : ℕ := 2 ^ 34 - 256
/-- The lengths of a stream and of a block's inner input, and a bound on the squares of their features under a code's gauge. -/
def outerLength : ℕ := 110592
def innerLength : ℕ := 122880
def squares (K : Coding) (length : ℕ) : P Tensor := do
  let x := (length / 8 : ℕ) + (← halfRoot) + 2; return x * x + (← entries channels) * K.off

/-- Up to this length of its input, a norm's numbers fit their planes: root bits for the length, whose square is at least
least ^ 2, and spill bits for the gain. -/
def norm (name : String) (length : Tensor) (least root : ℕ) (spill := 0) : G Unit := do
  let eps ← m.word (name ++ "_eps"); m.atMost (least ^ 2) eps 93
  let longest ← if spill = 0 then pure (2 ^ root - 1 : Tensor) else m.word "longest"
  if spill > 0 then
    m.atMost longest (2 ^ root - 1) root; m.atMost ((← m.word "gain") * longest + 1) ((2 ^ spill - 1) * 2 ^ 32) (spill + 32)
  m.atMost (length * length + eps + 1) (longest * longest) (2 * root)
/-- As Format.withinReach, on words. counts is 0 for heads that are normed later. -/
def reach (key : String) (w : Atom) (y : Tensor) : G Unit := do
  let rows := pair :: coordinate; let like (name : String) := rows.map fun a => axis (name ++ a.name) a.size
  let columns := like "column_"; let inner := like "inner_"; let all := w.sized.takeWhile (· ≠ pair) ++ rows ++ columns
  let outer (x : Tensor) := x * x.rename rows columns
  let reach ← m.word (key ++ "_reach"); let identity : Tensor ← marking (rows ++ columns) (129 ∣ ·); let scale ← m.word key
  let counts ← if m.family = "wide" then (1 - ·) <$> m.word (key ++ "_squared") else pure 1
  let products := (← m.word "often") * (outer y).summed (y.axes.removeAll (bare all)) +
    (m.weights.lookup ("first_" ++ key)).elim 0 (outer ·)
  let root := (← number all (2 ^ 41)) - 2 ^ 40
  let rest := (reach * reach - 128 * 16 * reach) * identity - scale * scale.rename rows.tail columns.tail * counts * products -
    (outer (root.rename columns inner)).summed inner
  m.atMost rest (16 * reach) 45; m.atMost (-rest) (16 * reach) 45
/-- Entries have their bits, and lines on features are short under their code's gauge. -/
def lines (key : String) (w : Atom) : G Unit := do
  let plain := without "routed_" key; inRange w
  for (keys, K, cap) in [(["q", "k", "v"], Coding.finest, "cap"), (["gate", "up"], .fine, "inner_cap")] do if plain ∈ keys then
    let (rows, feature :: columns) := w.sized.splitAt (w.axes.length - channels.length - 1) | throw "features"
    let gauge := axis s!"gauge{K.features}" K.features; let G : Tensor ← numbers [gauge, feature] K.gauge.flatten
    let y : Tensor ← stored "gauged" ((G * w).summed [feature]) (rows ++ gauge :: columns)
    notNegative (← confinedTo rows ((← m.word cap) - (y * y).summed (gauge :: columns))) (2 ^ 44)
    if key ∈ ["q", "k"] then m.reach key w y

/-! ## The activation, a b + v with three forms of the argument's planes: 1, 27 bits, the sign, and 14 bits of steps -/
def plane := axis "plane42" 43
def cellStarts : List ℕ := (replicate 7 15 ++ [16, 16, 16, 17, 17, 18, 18, 18, 18, 19, 19]).scanl (· + 2 ^ ·) 0
/-- The planes at both ends of each cell, and for negative arguments the same turned over. -/
def endPlanes : List ℤ := [id, (1 - ·)].flatMap fun (side : ℤ → ℤ) => cellStarts.zipIdx.flatMap fun (start, cell) =>
  let bits (x n : ℕ) : List ℤ := (range n).map (x.testBit · |>.toNat)
  [0, cellStarts.getD (cell + 1) 0 - start - 1].flatMap fun low =>
    1 :: (bits low 27 ++ 0 :: bits (if cell < 8 then cell else 2 ^ (cell - 4) - 1) 14).map side
/-- No form passes its bound, whatever the planes are. -/
def smallForms (half : String) : G Unit := do
  let x ← m.word (half ++ "silu"); m.atMost 0 (-43 * (x * x).summed [plane] + (← numbers [three] [2 ^ 38, 2 ^ 20, 2 ^ 52])) 54
/-- The word curve bounds the activation. Within a cell b stands still, and a and v move together: a upward, and no faster than
the argument over grain. So the ends of cells count, and the last cell ends after farthest units of a. -/
def curve (half : String) : G Tensor := do
  let [forms, farthest, slope, gates, grain, times, curve] ←
    ["silu", "farthest", "half_silu", "gates", "grain", "times", "curve"].mapM (m.word <| half ++ ·) | throw "curve"
  m.atMost (gates * sums) (2 ^ 27 - 256) 27
  let low : Tensor ← marking [plane] fun i => 0 < i ∧ i ≤ 27
  let [a, b, v] := (range 3).map (low * forms.fix [three] ·) | throw "curve"
  for zero in [b, v - slope * a, gates * (1 + times) - 96] do m.holds zero
  m.atMost 0 a 24
  m.atMost (a * grain) (← numbers [plane] (0 :: (range 27).map (2 ^ ·) ++ replicate 15 0)) 27
  m.atMost (gates * sums - cellStarts.getLast! + 1) ((farthest + 1) * grain) 28
  let ends := [axis "side" 2, axis "cell" 19, axis "end" 2]
  let [a, b, v] ← (range 3).mapM fun i => return (↑(← numbers (ends ++ [plane]) endPlanes) * forms.fix [three] i).summed [plane]
    | throw "curve"
  let value := a * b + v + ↑(← numbers ends (replicate 37 0 ++ 1 :: replicate 37 0 ++ [-1])) * (b + slope) * farthest
  m.atMost value curve 25; m.atMost (-value) curve 25; m.atMost (curve * sums + 1) (2 ^ 45) 45
  pure curve
/-- The word peak bounds a head's output. Weights of keys are first at the top and at most largest. Long classes divide finer,
and their multiplier stays large on the flattest row. -/
def averages (first largest bits : ℕ) : G Unit := do
  let finer := if m.longest > 1024 then 3 else 0; let o ← m.word "o"
  m.atMost (o + (m.longest * largest / 2 + 1 : ℕ)) ((← m.word "peak") * 2 ^ (26 + finer)) (max bits (41 + finer))
  if finer > 0 then m.atMost ((m.axesOf "o").foldl (fun x a => x * ones a) (18 * m.longest * first)) o 49

/-- **A layer of the family ints.** -/
def integer : G Unit := do
  let word := m.word; let wide ← wide
  m.atMost ((← word "cap") * (← squares .finest outerLength)) ((sums * 1024) ^ 2) 66
  m.atMost ((← word "inner_cap") * (← squares .fine innerLength)) ((sums * 1024) ^ 2) 66
  m.atMost (sums ^ 2) ((← word "often") * (← word "cap")) 60
  for (key, w) in m.weights do m.lines key w
  -- No sum of squares wraps.
  let [keep, weight, root, peak, middle, last, turns] ←
    ["keep", "weight", "root", "peak", "middle", "end", "turns"].mapM word | throw "words"
  let mut entry := (2 ^ 39 * (keep + 1) + (← entries m.queries) * 2 ^ 24 * (keep + 1) * weight) * 2 ^ 22
  for (half, _) in m.halves do
    m.smallForms half; entry := entry + 2 ^ 16 * ((2 ^ 29 + 2 ^ 26) * sums + 2 ^ 22) * everything (← word (half ++ "counts"))
  m.atMost entry (2 ^ 79) 80
  -- Queries, keys and scores.
  m.atMost (turns * (← fitted "model/turn" []) + 1 - turns) root 14
  for key in ["q", "k"] do
    m.atMost ((← word key) * (root * ((2 * sums ^ 2).sqrt + 1 : ℕ) + 1) + 1) ((2 ^ 15 - 130) * 2 ^ 24) 39
    m.atMost ((← word (key ++ "_reach")) * root + 1) (((← word (key ++ "_length")) - 10) * 2 ^ 24) 46
  m.atMost ((← word "boost") * (← word "q_length") * (← word "k_length")) scores 34
  m.averages 8110096 8110096 0; m.atMost peak (2 ^ 15 - 1) 15
  -- The two residual sums.
  m.atMost ((2 * outerLength + 2 * wide) * 2 ^ 24 + 512 * wide * (← entries m.queries) * weight * peak) middle 56
  m.norm "inner" middle (2 * innerLength) 44
  let updates ← m.halves.mapM fun (half, own) => do
    let curve ← own.curve half; return everything ((← word (half ++ "counts")) * (curve * sums + 2 ^ 22))
  m.atMost (keep * middle * 2 ^ 22 + 2 ^ 16 * wide * added updates) (last * 2 ^ 22) 78
  m.norm "outer" last (2 * outerLength) 53 36
end Scope
end Readable.Menu
