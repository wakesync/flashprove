-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Llama.lean: the function of the frames llama-5120 and llama-5120-cells (functions/ints/FUNCTION.md, "The model"). -/
import KL.Soft
namespace KL.Llama
open Finset Spec Ints

/-- Layer 0 is the start. Of the others every second one routes. -/
def routes (i : ℕ) : Bool := i % 2 = 0
def outer (i : ℕ) : Ints.Norm :=
  if i = 0 then {name := "outer", target := 1855425871872, width := 5120, shift := 24, top := 4, excess := 7, root := 29, m := 22, spill := 17}
  else {name := "outer", target := 15199648742375424, width := 5120, shift := 37, top := 4, excess := 7, root := 53,
        m := if routes i then 36 else 34, spill := if routes i then 36 else 33}
def inner : Ints.Norm := {name := "inner", target := 65970697666560, width := 5120, shift := 29, top := 5, excess := 8, root := 44, m := 28, spill := 0}

/-- exp may be laid in cells. Angles then have a bit more. -/
class Dial where
  cells : Option Cells
instance Dial.plain : Dial := ⟨none⟩
def turnBits [Dial] : ℕ := if Dial.cells.isSome then 24 else 23
/-- Twice the bound on a score has n bits. -/
def soft [Reach] (c : Cells) (n : ℕ) : Ten.Soft := let bound := 2 ^ (n - 1) - 256
  { (default : Ten.Soft) with shift := 40 + Reach.more, bound, ceiling := 2 ^ n + bound + 2 ^ c.cell * c.units.length + 1, top := n, far := n + 1, m := 19 + Reach.more, rest := 34 + Reach.more, cells := c, bits := 0, down := false }
def attended [Reach] [Dial] : ℤ → (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := Dial.cells.elim attend fun c => (soft c 0).attend

/-- A line's sum on the features of the inputs n. -/
def line (code : Code) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ j ∈ range code.length, ∑ c ∈ range 5120, code.feature (n c) j * w [j, c]
variable (w : Layer) (X : ℕ → Row)
def sums (key : String) (t : ℕ) (l : List ℕ) : ℤ := line codeFinest (fun c => (X t).code c / 8) fun k => w key (l ++ k)
def opened (key : String) (t : ℕ) (l : List ℕ) : ℤ := if t = 0 then w ("first_" ++ key) l else sums w X key t l
/-- Coordinate c of the half p of a head. -/
def rotated (t : ℕ) (y : ℕ → ℤ) (p c : ℕ) : ℤ := w "words/cos" [t, c] * y p + w "words/sin" [t, c] * if p = 0 then -y 1 else y 0
variable [Dial]
def query (t g h p c : ℕ) : ℤ := round (w "words/q" [g, h, c] * rotated w t (fun p => sums w X "q" t [g, h, p, c]) p c) turnBits
def key (t h p c : ℕ) : ℤ := round (w "words/k" [h, c] * rotated w t (fun p => opened w X "k" t [h, p, c]) p c) turnBits
def value (t h p c : ℕ) : ℤ := clamp (round (opened w X "v" t [h, p, c]) 8 + 2 ^ 14) 9 6 - 2 ^ 14
def score (t g h r : ℕ) : ℤ := word w "words/boost" * ∑ p ∈ range 2, ∑ c ∈ range 64, query w X t g h p c * key w X r h p c
variable [Reach] in
def middle (t c : ℕ) : ℤ := (X t).carry * sixteenths ((X t).code c) + word w "words/weight" *
  ∑ g ∈ range 5, ∑ h ∈ range 8, ∑ p ∈ range 2, ∑ k ∈ range 64, attended (w "words/o" [g, h]) (score w X t g h) (value w X · h p k) t * w "o" [c, g, h, p, k]

/-- What a half adds. Its matrices are read under the index at: none, or the expert. -/
def half (name : String) (groups : ℕ) (under : List ℕ) (n : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ g ∈ range groups, ∑ j ∈ range 128, w ("words/" ++ name ++ "counts") [g] *
    neuron w name g (line codeFine n fun k => w (name ++ "gate") (under ++ g :: j :: k)) (line codeFine n fun k => w (name ++ "up") (under ++ g :: j :: k)) *
    w (name ++ "down") (under ++ [c, g, j])
def logit (code : ℕ → ℤ) (e : ℕ) : ℤ := ∑ c ∈ range 5120, sixteenths (code c) * w "router" [e, c]
def shared (code : ℕ → ℤ) (c : ℕ) : ℤ := round (sigmoid.value share (largest (logit w code) 127) * sixteenths (code c)) 15 + 1024
def ending (i : ℕ) (V : ℕ → ℤ) (c : ℕ) : ℤ :=
  let code := inner.code w V
  word w "words/keep" * V c + half w "" (if routes i then 64 else 128) [] (code · / 8) c +
    if routes i then half w "routed_" 64 [first (logit w code) 127] (shared w code) c else 0

def stream [Reach] (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0, t => (outer 0).row (w 0) (u t)
  | i + 1, t => (outer (i + 1)).row (w (i + 1)) (ending (w (i + 1)) (i + 1) (middle (w (i + 1)) (stream w u i) t))
end KL.Llama
