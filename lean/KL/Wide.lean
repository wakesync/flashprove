-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Wide.lean: the function of the frame others-5376 (functions/ints/FUNCTION.md, "The wide frame"). -/
import KL.Ints
namespace KL.Ints
/-- The same curve for a finer argument. -/
def Form.finer (k : ℕ) (f : Form) : Form := (f.1, f.2.map fun q => (match q.1 with | .low i => .low (i + k) | p => p, q.2))
def Curve.finer (c : Curve) (k : ℕ) : Curve := ⟨c.low + k, max (c.offset * 2 ^ k) (-1), c.gates.map (Form.finer k)⟩
end KL.Ints
namespace KL.Wide
open Finset Spec Ints

def outer (i : ℕ) : Ints.Norm :=
  if i = 0 then {name := "outer", target := 1855425871872, width := 5376, shift := 24, top := 4, excess := 7, root := 40, m := 40, spill := 50, floored := true}
  else {name := "outer", target := 60798594969501696, width := 5376, shift := 39, top := 4, excess := 7, root := 55, m := 40, spill := 50, floored := true}
def inner : Ints.Norm := {name := "inner", target := 16888498602639360, width := 5376, shift := 37, top := 5, excess := 8, root := 53, m := 40, spill := 0, floored := true}

/-- The last 32 channels read as the constant 512. -/
def input (n : ℕ → ℤ) (c : ℕ) : ℤ := if c < 5344 then n c else 512 + 1024
def line (code : Code) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ j ∈ range code.length, ∑ c ∈ range 5376, code.feature (input n c) j * w [j, c]
/-- A head is (g, h, parity), and a coordinate in it (p, c). -/
def overHeads (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ := ∑ g ∈ range 5, ∑ h ∈ range 4, ∑ y ∈ range 2, ∑ p ∈ range 2, ∑ c ∈ range 64, f g h y p c
def squared (y : ℕ → ℤ) : ℤ := ∑ c ∈ range 5376, y c * y c
section
variable (w : Layer) (X : ℕ → Row)
def sums (key : String) (t : ℕ) (l : List ℕ) : ℤ :=
  if key ≠ "q" ∧ t = 0 then w ("first_" ++ key) l else line codeFinest (fun c => (X t).code c / 8) fun k => w key (l ++ k)
def squares (key : String) (t n : ℕ) : ℤ := overHeads fun g h y p c =>
  w ("words/" ++ key ++ "_together") [g, h, y, n] * w ("words/" ++ key ++ "_weights") [g, h, y, p, c] * sums w X key t [g, h, y, p, c] * sums w X key t [g, h, y, p, c]
/-- Factors 0 to 39 are those of q, 40 to 79 of k, 80 of attention's output and 81 of the dense neurons'. -/
def factor (t n : ℕ) (more : ℤ) : ℤ := w "words/norms" [1, n] / (Int.sqrt (squares w X "q" t n + squares w X "k" t n + more + w "words/norms" [0, n]) + 1)
def rotated (key : String) (first t g h y p c : ℕ) : ℤ :=
  let x p := factor w X t (first + (8 * g + (2 * h + y))) 0 * sums w X key t [g, h, y, p, c]
  w ("words/" ++ key) [g, h, y, c] * (w "words/cos" [t, y, c] * x p + w "words/sin" [t, y, c] * if p = 0 then -x 1 else x 0)
def turned (key : String) (first t g h y p c : ℕ) : ℤ := round (rotated w X key first t g h y p c) 31
def value (t g h y p c : ℕ) : ℤ := clamp (round (sums w X "v" t [g, h, y, p, c]) 8 + 2 ^ 14) 9 6 - 2 ^ 14
def score (t g h y r : ℕ) : ℤ := ∑ z ∈ range 2, w "words/join" [h, y, z] * ∑ p ∈ range 2, ∑ c ∈ range 64, turned w X "q" 0 t g h z p c * turned w X "k" 40 r g h z p c -
  w "words/far" [t / 32 - r / 32, 32 + t % 32 - r % 32]
def output (key : String) (t d : ℕ) : ℤ := overHeads fun g h y p c => attend (w "words/o" [g, h, y]) (score w X t g h y) (value w X · g h y p c) t * w key [d, g, h, y, p, c]
def middle (t c : ℕ) : ℤ := (X t).carry * sixteenths ((X t).code c) + factor w X t 80 (squared (output w X "second_o" t)) * output w X "o" t c
end

section
variable (w : Layer) (logit : ℕ → ℤ)
def gap (e : ℕ) : ℤ := 256 * (largest logit 255 - logit e) + e - first logit 255
def lifted (e : ℕ) : ℤ := 256 * (largest logit 255 - word w "words/lift") - gap logit e
def sigmoidOf (e : ℕ) : ℤ := (sigmoid.finer 8).value (share.finer 8) (lifted w logit e)
def powerOf (e : ℕ) : ℤ := (exp.finer 18).value (coarse.finer 18) (gap logit e) * (exp.finer 18).value (fine.finer 18) (gap logit e)
def keyOf (e : ℕ) : ℤ := (word w "words/by_sigmoid" * sigmoidOf w logit e + w "words/bonus" [e]) * 2 ^ 51 - gap logit e
/-- The expert whose key r others exceed. -/
def ranked (r : ℕ) : ℕ := first (fun e => if #{x ∈ range 256 | keyOf w logit e < keyOf w logit x} = r then 1 else 0) 255
def level (r : ℕ) : ℤ := lifted w logit (ranked w logit r) / 2 ^ 24
def near (l r : ℕ) : ℤ := if 49 * level w logit l ≤ 50 * level w logit r ∨ 50 * level w logit l ≤ 49 * level w logit r then 1 else 0
def mark (r : ℕ) : ℤ := w "words/rule" [0, r] + w "words/rule" [1, r] * sigmoidOf w logit (ranked w logit r) + w "words/rule" [2, r] * powerOf logit (ranked w logit r)
def total (r : ℕ) : ℤ := w "words/rule" [3, r] + w "words/rule" [4, r] * ∑ e ∈ range 256, powerOf logit e + w "words/rule" [5, r] * ∑ k ∈ range 12, mark w logit k +
  w "words/rule" [6, r] * if r < 2 then ∑ k ∈ range (12 - r), near w logit r (r + k) * powerOf logit (ranked w logit (r + k)) else 0
def blockShare (b : ℕ) : ℤ := ∑ r ∈ range 12, w "words/serves" [0, b, r] * (2 ^ 32 * mark w logit r / total w logit r)
def address (b : ℕ) : ℕ := (319 - ∑ r ∈ range 12, w "words/addresses" [b, r, ranked w logit r]).toNat
end

section
variable (w pool : Layer) (code : ℕ → ℤ)
def logit (e : ℕ) : ℤ := ∑ c ∈ range 5376, sixteenths (code c) * w "router" [e, c] + (w "words/bias" [e] - 2 ^ 41)
def shared (c : ℕ) : ℤ := round (sigmoid.value share (largest (logit w code) 255) * sixteenths (code c)) 15 + 1024
/-- A neuron is (block, group, number). -/
def overNeurons (f : ℕ → ℕ → ℕ → ℤ) : ℤ := ∑ b ∈ range 18, ∑ g ∈ range 8, ∑ j ∈ range 128, f b g j
def both (key : String) (b g j : ℕ) : ℤ := let a := address w (logit w code) b
  line codeFine (code · / 8) (fun k => w key (b :: g :: j :: k)) + line codeFine (shared w code) fun k => pool ("routed_" ++ key) (a / 8 :: a % 8 :: g :: j :: k)
def hidden (b g j : ℕ) : ℤ := neuron w "" (8 * b + g) (both w pool code "gate" b g j) (both w pool code "up" b g j)
def second (c : ℕ) : ℤ := overNeurons fun b g j => hidden w pool code b g j * w "second_down" [c, b, g, j]
def dense (c : ℕ) : ℤ := overNeurons fun b g j => w "words/loudness" [8 * b + g] * hidden w pool code b g j * w "down" [c, b, g, j]
def routed (c : ℕ) : ℤ := overNeurons fun b g j => let a := address w (logit w code) b
  blockShare w (logit w code) b * (w "words/loudness" [8 * b + g] * hidden w pool code b g j) * pool "routed_down" [a / 8, c, a % 8, g, j]
end
def ending (w pool : Layer) (X : ℕ → Row) (t c : ℕ) : ℤ := let code := inner.code w (middle w X t)
  word w "words/keep" * middle w X t c + word w "words/aside" * output w X "second_o" t c + factor w X t 81 (squared (second w pool code)) * dense w pool code c + routed w pool code c
/-- Two layers share their experts. -/
def poolOf (i : ℕ) : ℕ := (i - 1) / 2 * 2 + 1
def stream (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0, t => (outer 0).row (w 0) (u t)
  | i + 1, t => (outer (i + 1)).row (w (i + 1)) (ending (w (i + 1)) (w (poolOf (i + 1))) (stream w u i) t)
end KL.Wide
