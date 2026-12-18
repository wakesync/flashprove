-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 5 of a stage: from claims on tables to two weights on rows (spec/PROTOCOL.md, section 7). -/
import Protocol.Wholes
namespace Readable
open List

def Form.whole (f : Form) (w : ℕ) : KL.Even.Form := (f.const.num, ((range w).map fun i => (i, (f.coef i).num)).filter (·.2 ≠ 0))
/-- The total of an entry constraint over so many entries is 0 only if it is 0 at each: nothing cancels or wraps. -/
def definite (t : Table) (w entries : ℕ) : P Unit := do
  let all := t.rules.map fun r => r.map (Prod.map (·.whole w) (·.whole w))
  require (all.all fun l => (entries : ℤ) * (l.map fun q => q.1.size * q.2.size).sum ≤ 2 ^ 126)
    s!"the constraints of {t.name} may wrap"
  requireRising all
/-- A table's Gram matrix G(i, j) is the sum over cards, places and lanes of row i x row j. Batches in that unused rows are 0,
and twice each entry constraint and plane of zeros, summed over all entries. For bits, a plane's total is G's diagonal. -/
def entryConstraints (t : Table) (rows := t.rows) (chunks : Ex := .number t.chunks) : P Secret := do
  let G ← newSecret [rows, rows]; let used := t.slots * t.width
  if used < t.rows then
    let coin ← coins (t.rows - used)
    claim G fun G => sum i < coin.size; coin i * G [used + i, used + i]
  if t.rules.length + t.zeros = 0 then return G
  let coin ← coins (t.rules.length + t.zeros); let pairs := t.rules.flatten; let w := t.width - t.zeros
  let stack (forms : List Form) : P (Leaf × Leaf) := return (
    ← given "numbers" [forms.length, w] (.dense (forms.flatMap fun f => (range w).map (f.coef · |>.num)).toArray),
    ← given "numbers" [forms.length] (.dense (forms.map (·.const.num)).toArray))
  require (pairs.all fun (f, g) => [f, g].all fun x => x.const.isInt ∧ x.coefs.all fun (i, c) => i < w ∧ c.isInt) "forms"
  definite t w (32 * (← cards) * t.A * t.chunks * t.slots)
  let (f, f₀) ← stack (pairs.map (·.1)); let (g, g₀) ← stack (pairs.map (·.2))
  -- The sum over all products k of the coin of k's constraint x e(k). The first constraints have one product each.
  let single := (t.rules.takeWhile (·.length = 1)).length
  let others := (t.rules.zipIdx.flatMap fun (rule, i) => rule.map fun _ => i).zipIdx.drop single
  let overProducts (e : Ix → Ex) := (sum k < single; coin k * e k) + total (others.map fun ((i, k) : ℕ × ℕ) => coin i * e k)
  let cells ← define "weights on cells" <| arr x < t.width, y < t.width;
    total ((range t.zeros).map fun z => 2 * same x y * same x ↑(w + z) * coin ↑(t.rules.length + z)) +
    sum i < w, j < w; same x i * same y j * overProducts fun k =>
      f [k, i] * g [k, j] + g [k, i] * f [k, j] + 2 * same i j * (f [k, i] * g₀ [k] + g [k, i] * f₀ [k])
  claim G fun G => sum slot < t.slots, i < t.width, j < t.width; cells [i, j] * G [t.width * slot + i, t.width * slot + j]
  addKnown (.number (2 * 32 * (← cards) * t.A * t.slots) * chunks * overProducts fun k => f₀ [k] * g₀ [k])
  pure G

/-- The terms a Q b + a l. Q is the sum of onSquares(table) G, and l that of onTotals(table) T and of all row values,
each table's under the weights onValues on (card, claim, j1, j2). -/
structure TwoRows where
  (a b : Arr)
  (onSquares onTotals : Ix → Ex)
  onValues : List Reduced
/-- Batches in that each row's total T is G's diagonal. Returns the weights on all G, all T and each table's z.
The row values of a copy in pieces may lie on the rows of the whole. -/
def weightsOnRows (grams : List Secret) (tables : List (Placed × List Secret)) (rows : ℕ) : P (Leaf × Arr × List Leaf) := do
  let c ← cards; let n := grams.length
  let onTable ← coins n; let (onRow, _) ← eqCoins rows
  let onGrams ← (← grams.zipIdx.filterM (hasTerms ·.1)).mapM fun (G, table) =>
    return (table, ← define "weights on G" (← weightsOn G))
  let W ← define "weights on G" <| arr k < n, i < rows, j < rows; -same i j * onTable k * onRow [i] +
    total (onGrams.map fun ((table : ℕ), w) =>
      sum x < w.shape.head!, y < w.shape.head!; same k table * same i x * same j y * w [x, y])
  let onValues ← tables.mapM fun (t, zs) => do
    let thetas ← zs.mapM fun z => do define "weights on z" (← weightsOn z)
    define "weights on z" <| arr card < c, k < zs.length, j1 < t.J1, j2 < t.J2, i < rows; total (thetas.mapIdx fun number θ =>
      sum r < t.rows; same k number * same i r *
        if θ.shape[3]! = t.rows then θ [card, j1, j2, r] else θ [card, j1, 0, t.rows * j2 + r])
  pure (W, arr k < n, i < rows; onTable k * onRow [i], onValues)
/-- One sum-check runs over all entries of all G, T and z. Further summands on row values come last. -/
def twoRows (grams : List Secret) (tables : List (Placed × List Secret)) (rows : ℕ) (further : List Summand) : O TwoRows := do
  let (W, onTotals, onValues) ← weightsOnRows grams tables rows
  let summands := [↑W, onTotals].map ({ Summand.dense · with byCard := false }) ++ onValues.map (Summand.dense ·) ++ further
  let G :: T :: zs := (← move summands).left | throw "rows"
  pure ⟨T.weights[1]!, G.weights[1]!, (G.coef * G.eq 0 ·), (T.coef * T.eq 0 ·), zs⟩
end Readable
