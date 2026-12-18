-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of the family wide, whose further norms and router are kinds (functions/menu/FUNCTION.md). -/
import Protocol.Hiding.IntegerFormat
namespace Readable.Menu.Scope
open List Model Format
variable [M : Outline] (m : Scope)
def kind (name : String) : Scope := { m with switch := s!"{m.place}/{m.family}/{name}" }
def normed := ["q", "k", "o", "down"]
/-- The most that a table of angles stretches a pair. -/
def stretch : P Tensor := fitted "model/wide/root" [axis "angles" 2]
def outerNorm (length : Tensor) (least root : ℕ) : G Unit := do
  m.norm "outer" length least root 50; m.atMost (← m.word "outer_floor") (← m.word "longest") 63

/-- By the distance of a key in spans and positions, its loss is 0 and then lost, and 0 for the nearest 1,024. -/
def window (far : Tensor) : G Unit := do
  let [d, e] := far.axes | throw "far"
  let lost : Tensor := ((2 * scores + 2 ^ 23 + 2) / 3 : ℕ)
  let half (first : ℕ) : P Tensor := return (↑(← mapOf [pos] [e] (range' first 32)) * far).summed [e]
  for zero in [far * (lost - far), (← shifted far e 0) * (lost - (← shifted far e 1)),
    (← shifted (← half 0) d 1) - (← shifted (← half 32) d 0), (far.fix [d] 31).fix [e] 63] do Menu.holds zero
/-- Scaled or normed, queries and keys fit two bytes and keep their lengths. -/
def headBounds (key : String) (root : Tensor) : G Unit := do
  let word (ending : String) := m.word (key ++ ending); let target ← word "_target"
  let (heads, others) := (m.axesOf (key ++ "_together")).splitAt 3
  let same ← (heads.zip others).foldlM (init := 1) fun (x : Tensor) (a, b) => return x * ↑(← marking [a, b] ((a.size + 1) ∣ ·))
  let itself := (same * (← word "_together")).summed others
  let [scale, isNormed, most, least, reach] ← ["", "_squared", "_most", "_least", "_reach"].mapM word | throw "words"
  m.atMost isNormed (← isOn (m.kind key).switch) 1
  m.atMost (least * least) (itself * (← word "_weights") * 4 ^ 8) 49
  m.atMost ((1 - isNormed) * scale * (← word "_factor")) (scale * 2 ^ 8) 49
  m.atMost ((1 - isNormed) * scale * (← m.word "head_sum") * 2 ^ 8) (scale * most) 63
  m.atMost (isNormed * target * 2 ^ 8) (most * least) 112
  m.atMost (isNormed * scale * target) (reach * least) 119
  m.atMost (scale * most * root * 1449) ((2 ^ 15 - 131) * 2 ^ 41) 91
  m.atMost (reach * root + 1) (((← word "_length") - 10) * 2 ^ 23) 63
/-- The router's rule has seven words for each rank: three for a score, and four for the total that divides it. No share passes
the word largest at any corner of the ranges of sigmoid and power. -/
def shares (experts : Axes) : G Unit := do
  let word := m.word; let rule ← word "rule"
  let [eight, rank] := rule.axes | throw "rule"
  let x (k : ℕ) := rule.fix [eight] k; let bonus ← word "bonus"; let bySigmoid ← word "by_sigmoid"; let flat ← word "flat"
  m.atMost (← word "bias") (2 ^ 42) 49; m.atMost (← word "lift") (2 ^ 41) 56
  m.atMost (bySigmoid * 2 ^ 11 + bonus) (2 ^ 14 - 2) 42
  m.holds (flat * (bySigmoid + everything bonus))
  let score (sigmoid power : Tensor) := x 0 + x 1 * sigmoid + x 2 * power; let top := score (2 ^ 11) (2 ^ 23)
  m.atMost top (2 ^ 24 - 1) 63
  m.atMost (x 3 + (x 4 * (← entries experts) + x 6 * 8) * 2 ^ 23 + x 5 * everything top) (2 ^ 56 - 1) 105
  m.atMost 1 (x 3 + x 4 + x 5 * (x 0 + x 2 * flat).fix [rank] 0) 84
  for sigmoid in [(0 : Tensor), 2 ^ 11] do for power in [(0 : Tensor), 2 ^ 23] do
    let total := x 3 + (x 4 + x 6 * ↑(← marking [rank] (· < 2))) * power + x 5 * score sigmoid power
    m.atMost (score sigmoid power * 2 ^ 32) ((← word "largest") * total) 119
  m.atMost ((2 * innerLength + 2 * (← wide)) * (← wide) * 2 ^ 15) (2 ^ 40 - 256) 40

/-- **A layer of the family wide.** 32 channels are the constant 512. -/
def general (dense : Axes) : G Unit := do
  let word := m.word; let wide ← wide; let fixed : Tensor := 32 * 512 ^ 2
  let bytes (n : ℕ) : Tensor := (127 * (256 ^ n - 1) / 255 : ℕ)
  let outer ← squares .finest outerLength; let cap ← word "cap"; let headSum ← word "head_sum"
  m.atMost (cap * outer) ((sums * 1024) ^ 2) 66; m.atMost (outer + fixed) ((← word "often") * 1024 ^ 2) 60
  m.atMost (cap * (outer + fixed)) (headSum * headSum * 1024 ^ 2) 80; m.atMost (2 ^ 22) headSum 24; m.atMost headSum 8257120 24
  m.atMost ((← word "inner_cap") * ((← squares .fine innerLength) + fixed)) ((sums * 1024) ^ 2) 66
  for (key, w) in m.weights do
    m.lines key w
    if key ∈ ["o", "second_o", "down", "routed_down"] then
      let line ← word (key ++ "_line"); let y : Tensor := w * (← if key = "down" then word "loudness" else pure 1)
      Menu.atMost m.switch w.sized ((y * y).summed (w.axes.dropWhile (· ≠ channels.getLast!)).tail) (line * line) 63
  let [root, peak, middle, last] ← ["root", "peak", "middle", "end"].mapM word | throw "words"
  m.atMost (everything ((← word "pick") * (← stretch)) + (← word "still")) root 14
  for name in normed do
    let own ← word (name ++ "_root"); let factor ← word (name ++ "_factor")
    (m.kind name).atMost (own * own) (← word (name ++ "_eps")) 98
    (m.kind name).atMost ((← word (name ++ "_target")) + 1) ((factor + 1) * (own + 1)) 91
    m.atMost (← word ("plain_" ++ name)) factor 20
  for key in ["q", "k"] do m.headBounds key root
  -- A head's scores may add those of its partner, and lose by distance.
  let far ← word "far"; let join ← word "join"
  let [_, _, second, partner] := join.axes | throw "join"
  m.atMost far (← word "far_most") 42
  let lengths := ((← word "q_length").summed (m.queries.take 1) * (← word "k_length")).rename [second] [partner]
  m.atMost ((join * lengths).summed [partner] + (← word "far_most")) scores 70
  window far; m.averages 8257536 8273920 56; m.atMost peak (2 ^ 15 - 1) 28
  m.routed.shares (m.axesOf "bonus")
  for (half, own) in m.halves do
    let peaks ← word (half ++ "peaks"); let longest ← word (if half = "" then "h_length" else "loudest")
    own.smallForms half
    own.atMost ((← own.curve half) * sums) ((peaks - 1) * 2 ^ 22 + (2 ^ 22 - 1)) 49
    let loud ← if half = "" then pure peaks else (· * peaks) <$> word "routed_loudness"
    own.atMost (128 * everything (loud * loud)) (longest * longest) 84
  -- The two outputs, their norms, and the two residual sums.
  let o := (← word "heads_root") * peak; let h ← word "h_length"
  for (name, axes) in [("heads_root", m.queries), ("dense_root", dense)] do
    m.atMost (← entries axes) ((← word name) * (← word name)) 16
  for (name, most, n) in [("o", (← word "second_o_line") * o, 5), ("down", 128 * (← word "dense_root") * h, 6)] do
    (m.kind name).atMost most (bytes n) (8 * n)
    (m.kind name).atMost (wide * wide * most * most + (← word (name ++ "_eps"))) (4 ^ 51 - 1) 102
  m.atMost ((2 * outerLength + wide) * 2 ^ 24 + wide * (← word "o_factor") * (← word "o_line") * o) middle 84
  m.norm "inner" middle 15360 53
  let update := (← isOn (m.kind "o").switch) * (← word "aside") * (← word "second_o_line") * o +
    (← word "down_factor") * (← word "down_line") * h +
    (← isOn m.routed.switch) * (← word "routed_down_line") * everything (← word "largest") * (← word "loudest")
  m.atMost ((← word "keep") * middle + wide * update) last 98
  m.atMost middle (bytes 6) 48; m.atMost last (bytes 7) 56
  m.outerNorm last 55296 55
/-- A norm is on only with its block, and then the plain factor is 0. A layer has one table of angles or none,
and experts for all ranks. -/
def generalSwitches : G Unit := do
  for name in normed do Menu.holds ((← isOn (m.kind name).switch) * (1 - (← isOn m.switch)))
  for name in normed do (m.kind name).holds (← m.word ("plain_" ++ name))
  m.holds (everything (← m.word "pick") + (← m.word "still") - 1)
  notNegative ((← isOn m.routed.switch) * ((← entries (m.axesOf "bonus")) - 8)) 256
end Readable.Menu.Scope
