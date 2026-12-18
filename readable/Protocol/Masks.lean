-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The mask polynomial U of a sum-check (spec/MACHINE.md, section 6). It serves hiding. Soundness needs only that the claim gains
a term that is linear in masks which were committed before the sum-check's first coin, so this page may be skipped at first.
U is the sum over i ≤ k and e of σ(i, e) X_i ⋯ X_(k-1) P_e, with P_0 = 1 and P_e the sum of the e-th powers of the variables.
Powers from D on occur for the first five variables only, and the last round may have more masks. The masks are taken in an order
(their rank) in which each message has one mask with the weight 1. -/
import Protocol.Transcript
namespace Readable
open KL List

/-- The rounds that may take lanes, and their degree then (Protocol/Sumcheck). -/
def steepRounds := 5
def steepDegree := 17
/-- The number of rounds, and the degrees of most rounds, of the first five and of the last. -/
structure Degrees where
  (rounds D E last : ℕ)
namespace Degrees
variable (g : Degrees)
def more : ℕ := g.last - g.D
def at' (a : ℕ) : ℕ := if a + 1 = g.rounds then g.last else if a < steepRounds then g.E else g.D
/-- How many variables have the power e, and the first rank of its masks. -/
def reach (e : ℕ) : ℕ := if e < g.D then g.rounds else if e < g.E then steepRounds else 0
def first (e : ℕ) : ℕ := g.more + ((range' (e + 1) (g.E - e - 1)).map (g.reach · + 1)).sum
def masks : ℕ := g.first 0 + g.rounds + 1
/-- The degrees for which the ranks are as said. -/
def ranked : Bool := 0 < g.D ∧ g.D ≤ g.E ∧ g.D ≤ g.last ∧ (g.D < g.E → 5 ≤ g.rounds)
/-- 1 at (rank, mask). -/
def ranking : W Leaf := do
  let steep := if g.E > g.D then steepRounds + 1 else 0
  let blocks := [(0, g.E, 0, steep), (steep * g.E, g.D, steep, g.rounds + 1 - steep)].filter (·.2.2.2 > 0)
  let turned ← blocks.mapM fun (_, _, _, n) => define "turned" (arr m < n, i < n; same (m + i) ↑(n - 1))
  define "ranking" <| arr j < g.masks, t < g.masks;
    (sum i < g.more; same j i * same t (↑(g.masks - g.more) + i)) +
    total ((blocks.zip turned).map fun ((start, step, i₀, n), back) =>
      total ((range' 1 (step - 1)).map fun e => sum i < n; same j (↑(g.first e + i₀) + i) * same t (↑(start + e) + step * i)) +
      sum m < n, i < n; same j (↑(g.first 0 + g.rounds + 1 - i₀ - n) + m) * same t (start + step * i) * back [m, i])
/-- U(r) in terms of the messages' shares: the weights on the masks, by rank. -/
def weights (r : List Coin) : W Leaf := do
  let k := g.rounds
  let up ← constants ((range (k + 1)).map (2 ^ ·)); let down ← constants ((range (k + 1)).map fun m => 2 ^ (k - m))
  let bands := [(g.D - 1, max 1 (g.D - 1))] ++ if g.E > g.D then [(g.E - 1, g.E - g.D)] else []
  -- By round a: the products of the coins from round i up to a, and the sums of the coins' powers.
  let mut products : List Arr := [default]; let mut powers : List (List Arr) := [bands.map fun _ => default]
  for (x, a) in r.dropLast.zipIdx do
    let before := products.getLast!
    products := products.concat ↑(← define "products" (arr i < a + 1; same i a * x + sum h < a; same i h * x * before [h]))
    powers := powers ++ [← (bands.zip powers.getLast!).mapM fun ((top, n), before) => do
      if g.reach top ≤ a + 1 then return before
      let own (e : Ix) := total ((range' (top + 1 - n) n).map fun d => same e ↑(top - d) * x.pow d)
      pure ↑(← define "powers" (arr e < n; own e + before [e]))]
  -- The share of the coefficient of X^n in the message after b rounds have begun; b = 0 is the total over the cube.
  let share (b n : ℕ) : W Leaf := do
    let later := k - b; let a := b - 1
    let bandTerms ← ((bands.zip powers[a]!).filter fun q => b ≤ g.reach q.1.1 ∧ n = 0 ∧ 0 < q.1.1).mapM fun ((top, w), sums) => do
      let len := g.reach top + 1 - b
      let ones ← constants ((range len).map fun x => (2 * (len - 1) - x : ℕ) * 2 ^ x / 2)
      pure fun j : Ix => let rank (e m : Ix) := same ((g.reach top + 1) * e + ↑(g.first top + b) + m) j
        (if len > 1 then sum e < w, m < len; rank e m * ones [m] else 0) +
        if b > 1 then sum e < w, m < len; rank e m * up [m] * sums [e] else 0
    define "share" <| arr j < g.masks;
      if n > g.D ∧ later = 0 then same ↑(n - 1 - g.D) j
      else if n > 0 then same ↑(g.first (n - 1) + a) j + (sum i < a; same (g.first (n - 1) + i) j * products[a]! [i]) +
        sum m < g.reach n - a; same (↑(g.first n + b) + m) j * up [m]
      else same ↑(g.first 0 + later) j + (sum h < later; same (g.first 0 + h) j * down [b + h]) +
        (if later > 0 then sum y < g.more; .number (2 ^ (later - 1)) * same y j else 0) + total (bandTerms.map (· j))
  let whole ← share 0 0
  let rest ← r.zipIdx.flatMapM fun (x, a) => (0 :: range' 2 (g.at' a - 1)).mapM fun n => do
    let u ← share (a + 1) n
    pure fun j : Ix => (x.pow n - .number (if n = 0 then 2 else 1) * x) * u [j] * productOf (r.drop (a + 1))
  define "weights of masks" (arr j < g.masks; whole [j] * productOf r + total (rest.map (· j)))
end Degrees
end Readable
