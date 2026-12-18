-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a stack keeps of tensors in tiles (Protocol/Hiding/Tiles). -/
import Protocol.Sumcheck
import Protocol.Hiding.Words
namespace Readable
open List

/-- Rows of tiles of one size, or of tensors at public places. A tensor has so many bits of places, and a number in its tree. -/
structure Area where
  (name : String) (tile first rows places : ℕ) (tensors : List (ℕ × ℕ))
deriving DecidableEq
namespace Area
variable (x : Area)
def tiles : ℕ := x.rows * x.places / 2 ^ x.tile
def bits : ℕ := (x.tensors.map (·.1)).foldl max 0
/-- Public places follow one another, the largest tensors first. -/
def starts : List (ℕ × ℕ) × ℕ :=
  let sorted := x.tensors.sortBy (·.1 ≥ ·.1); let firsts := sorted.scanl (· + 2 ^ ·.1) 0
  ((sorted.map (·.2)).zip firsts, firsts.getLast!)
/-- **Labels**: a one-hot on (tensor, tile), and one on (bit, value, tile) for each bit of a tile's number, 1 at both values past
its tensor's bits. -/
def labels : P (Arr × Arr) := do
  let n := x.tensors.length; let bits := x.bits - x.tile
  let hot ← word s!"{x.name}/tensor" (n * x.tiles); let number ← word s!"{x.name}/number" (bits * 2 * x.tiles)
  pure (arr s < n, t < x.tiles; hot [x.tiles * s + t], arr b < bits, e < 2, t < x.tiles; number [x.tiles * (2 * b + e) + t])
/-- On each tile, its tensor's coefficient x eq(r, its number). -/
def onTiles (coefs : List (ℕ × Ex)) (r : List Coin) : P Leaf := do
  let (hot, number) ← x.labels; let n := x.tensors.length
  let factors ← (r.take (x.bits - x.tile)).zipIdx.mapM fun (k, (b : ℕ)) =>
    define "factor of a label" (arr t < x.tiles; sum e < 2; eqAt [k] e * number [b, e, t])
  let C ← define "coefficients" (arr s < n; total (coefs.map fun (i, coef) => same s ↑((x.tensors.map (·.2)).idxOf i) * coef))
  define "on tiles" (arr t < x.tiles; sum s < n; C [s] * hot [s, t] * product (factors.map (· [t])))
def summand (cards rows low : ℕ) (known : List (List ℕ × (List Ix → Ex))) : Summand :=
  { byCard := true, dims := stacked [cards, rows, x.places / low, low], known, unknown := [([0, 1, 2, 3], 1)] }
/-- The terms that the sum-check over the tensors' places left at r, as one on the area's rows. -/
def onRows (coefs : List (ℕ × Ex)) (r : List Coin) : P Summand := do
  let c ← cards; let onCard ← eqArray (r.drop (r.length - log2 c)) c
  if x.tile > 0 then
    let on ← x.onTiles coefs (r.drop x.tile); let high := x.places / 2 ^ x.tile
    return x.summand c x.rows (2 ^ x.tile)
      [([1, 2], fun is => on [high * is[0]! + is[1]!]), ([3], ← eqArray (r.take x.tile) (2 ^ x.tile)), ([0], onCard)]
  let low := if x.rows = 1 then 2 ^ log2 x.starts.2 else x.places
  let terms ← x.tensors.flatMapM fun (bits, n) => (coefs.filter (·.1 = n)).mapM fun (_, coef) => do
    let own ← eqArray (r.take bits) (2 ^ bits)
    pure fun i : Ix => sum j < 2 ^ bits; same i (↑(x.starts.1.lookup n).get! + j) * coef * own [j]
  let on ← define "on places" (arr i < x.rows * low; total (terms.map (· i)))
  pure (x.summand c x.rows low [([1, 3], fun is => on [low * is[0]! + is[1]!]), ([2], (same ·.head! 0)), ([0], onCard)])
end Area

/-- A claim there: its summand over columns, and then those over numbered tensors' places and those over rows from a first one on.
These take what the first leaves: its coefficient, perhaps its weights on cards, and eq on (index, first round, size). -/
structure TileClaim where
  /-- The oracle's stack, first row, rows and areas. -/
  place : ℕ × ℕ × ℕ × List Area
  (columns : Summand) (places rows : List (ℕ × Summand)) (byCard : Bool) (above : List (ℕ × ℕ × ℕ))
def TileClaim.next (x : TileClaim) (left : Reduced) (r : List Coin) : P (List (ℕ × Summand) × List (ℕ × Summand)) := do
  let eqs ← x.above.mapM fun (i, first, n) => return (i, ← eqArray ((r.drop first).take (log2 n)) n)
  let more (is : List Ix) := left.coef * (if x.byCard then left.eq 0 is.head! else 1) * product (eqs.map fun (i, w) => w [is[i]!])
  let weighed := map fun (n, s) => (n, { s with known := s.known.modifyHead fun (axes, w) => (axes, fun is => more is * w is) })
  pure (weighed x.places, weighed x.rows)
end Readable
