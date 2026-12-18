-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Every.lean: the transformer of KL/Ten at every length, by segments of keys, which are joined (functions/planes/whole.py). -/
import KL.Ten
namespace KL.Every
open Finset Spec Ints Ten

/-! ## One head. A segment has n keys, and t is the query's row. -/
section
variable (A : Soft) (J : Join) (n t : ℕ) (scale : ℤ) (score value : ℕ → ℤ) (j : ℕ)
/-- The last key that the row reads in segment j, counted from its start. -/
def upTo : ℕ := min (t - n * j) (n - 1)
def top : ℤ := largest (score <| n * j + ·) (upTo n t j)
def _root_.KL.Ten.Soft.octave : ℤ := A.cells.elim 1 fun c => 2 ^ (c.cell + 1)
/-- The whole steps that lie between the row's top and the segment's. -/
def drop : ℕ := ((largest score t - top n t score j - 1) / A.octave).toNat
def level : ℤ := largest score t - drop A n t score j * A.octave
/-- The sum of the values under the weights of segment j. -/
def part : ℤ := ∑ r ∈ range (upTo n t j + 1), A.weight (level A n t score j - score (n * j + r)) * value (n * j + r)
def _root_.KL.Ten.Join.weight (e : ℕ) : ℤ := J.weights.getD e 0
def joined : ℤ := ∑ j ∈ range (t / n + 1), J.weight (drop A n t score j) * part A n t score value j
/-- The further bits of the divisor. -/
def more : ℕ := J.live + if t < n then 0 else J.finer
/-- All keys up to t. -/
def across : ℤ := let total := joined A J n t score fun _ => 1
  round ((2 * (scale * 2 ^ more J n t) + A.near * total) / (2 * total) * joined A J n t score value) (A.shift + more J n t)
/-- The keys of the row's segment. -/
def inside : ℤ := A.attend scale (score <| n * (t / n) + ·) (value <| n * (t / n) + ·) (t % n)
end
/-- The keys from o on. -/
def since (A : Soft) (J : Join) (o n t : ℕ) (scale : ℤ) (score value : ℕ → ℤ) : ℤ := across A J n (t - o) scale (score <| o + ·) (value <| o + ·)

/-! ## The model -/
def _root_.KL.Ten.Longer.join (G : Longer) (i : ℕ) : Join := G.joins.getD (i - 1) default
def _root_.KL.Ten.Longer.warm (G : Longer) (t : ℕ) : ℤ := G.warmth.getD ((t + G.offset) / G.chunk) 0
section
variable (S : Settings) (G : Longer) (L : Block) (J : Join) (w : Layer) (X : ℕ → Row)
def query (t g h p c : ℕ) : ℤ := let y p := sums S w X "q" t [g, h, p, c]; let s := L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0
  if L.rotary then round (s * rotated S L (t % G.chunk) y p c) L.q.shift else round (s * (G.warm t * y p)) (L.q.shift + G.bits)
def key (t h p c : ℕ) : ℤ := round (L.k.scale.getD (64 * h + c) 0 * rotated S L (t % G.chunk) (fun p => opened S w X "k" t [h, p, c]) p c) L.k.shift
def score (t g h r : ℕ) : ℤ := L.boost * ∑ p ∈ range 2, ∑ c ∈ range 64, query S G L w X t g h p c * key S G L w X r h p c
/-- The first chunk's rows read their keys as one. -/
def attended (t g h p c : ℕ) : ℤ := (if t < G.chunk then inside L.soft G.chunk else (if J.weights = [] then inside L.soft else since L.soft J (if L.rotary then t - t % G.chunk else 0)) G.keys) t (L.scale.getD (Dims.heads * g + h) 0) (score S G L w X t g h) (value S L w X · h p c)
def middle (t c : ℕ) : ℤ := (X t).carry * halfSteps (S.code.bits + 3) L.before ((X t).code c) + L.weight * ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
  attended S G L J w X t g h p k * w "o" [c, g, h, p, k]
end
def chunked (S : Settings) (G : Longer) (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0, t => (S.outer 0).row (S.code.bits + 3) (u t)
  | i + 1, t => (S.outer (i + 1)).row (S.code.bits + 3) (ending (S.block (i + 1)) (w (i + 1)) (middle S G (S.block (i + 1)) (G.join (i + 1)) (w (i + 1)) (chunked S G w u i) t))
/-- **The function.** -/
def stream (S : Settings) : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → Row := S.longer.elim (Ten.stream S) (chunked S)
end KL.Every
