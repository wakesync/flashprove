-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a stage does more for a region (spec/HIDING.md, section 6, "Pages"). Weights that depend on labels are masked operands. -/
import Protocol.Hiding.Labels
import Protocol.Fold
namespace Readable
open List

/-- Each member has a Gram matrix, and so have the blank pages. Batches in that blank pages and rows past a member's own are 0,
and the members' entry constraints on their live chunks. -/
def Region.entryConstraints (R : Region) : P (List Secret) := classOnly do
  let blank ← newSecret [pageRows, pageRows]; let onBlank ← coins pageRows
  claim blank fun G => sum i < pageRows; onBlank i * G [i, i]
  let onMember ← coins R.members.length; let onRow ← coins pageRows
  let grams ← R.members.zipIdx.mapM fun (t, (i : ℕ)) => do
    let live ← define "live" (arr j < t.chunks; R.overChunks i fun _ number => same j number)
    let G ← Readable.entryConstraints t pageRows (sum j < t.chunks; live [j])
    claim G fun G => sum past < pageRows - t.rows; onMember i * onRow (t.rows + past) * G [t.rows + past, t.rows + past]
    pure G
  pure (grams ++ [blank])

/-- A claim on a member: the member's number, the claim's number among its own, and its weights on the row values. -/
structure MemberClaim extends RowValues where
  (member number : ℕ) (weights : Leaf)
/-- **Step 1.** z(card, claim, page, row) is the row value under that claim of the page's member. Takes the claims off,
for a product of z and its weights. -/
def Region.takeClaims (R : Region) (rowValues : List (List RowValues)) (rows : ℕ) : P (List MemberClaim × Summand) := classOnly do
  let claims ← (rowValues.zipIdx.flatMap fun (zs, i) => zs.zipIdx.map (·, i)).mapM fun ((z, n), i) => do
    require (z.table.J2 = R.members[i]!.J2) "row values of another cut"
    return ⟨z, i, n, ← define "weights on z" (← weightsOn z.z)⟩
  pure (claims, { dims := stacked [← cards, largest (1 :: rowValues.map length), R.J1, rows], byCard := true,
                  unknown := replicate 2 ([0, 1, 2, 3], 1) })

/-- A region with its first number, what step 1 and the lanes' rounds left, and the weights on G and totals by member. -/
structure OnPages where
  (region : Region) (first : ℕ) (claims : List MemberClaim) (left lanes : Reduced) (ofL : Ex) (onSquares onTotals : Ix → Ex)
/-- **Step 2.** linear and squares are what the reduction of u's sheet left. All weights that depend on
labels are at points by now, and their terms become one on addresses, in three parts: those on z, on u by claims, and on u and its
squares by G and totals. Runs of blocks that share all but the last bits of their numbers are summed first. -/
def OnPages.toAddresses (x : OnPages) (f : Folded) (linear squares : Reduced) : P Addressed := classOnly do
  let ⟨R, first, claims, r, lanes, ofL, onSquares, onTotals⟩ := x
  let [c, _, blocks, n] := f.u.shape | throw "u"
  let kinds := R.members.length + 1; let run := (R.blocks.gcd (first / block)).gcd (2 * block / n); let runs := R.blocks / run
  let rows := squares.weights[1]!.size; let columns := linear.weights[2]!.size
  require (n * run ∣ columns ∧ squares.coefs.length = 2 ∧ log2 rows = log2 linear.weights[1]!.size ∧
    ((f.sides - 1) * blocks + first / block + R.J1 * R.blocks) * n ≤ rows * columns) "squares"
  let (low, rest) := linear.points[2]!.splitAt (log2 n); let (middle, high) := rest.splitAt (log2 run)
  let low ← eqArray low n; let middle ← eqArray middle run; let high ← eqArray high (columns / n / run)
  let coarse ← define "coarse point" <| arr side < f.sides, page < R.J1, i < runs;
    sum row < linear.weights[1]!.size, j < high.size;
      same (high.size * row + j) (↑(first / block / run) + blocks / run * side + runs * page + i) * linear.eq 1 row * high [j]
  let onSide (side : Ix) := sum card < f.onCard.size; lanes.coef * f.onCard [card] * ofL * r.eq 0 (f.onCard.size * side + card)
  let onPage ← define "weights on pages" <| arr part < 3, i < runs, page < R.J1; same part 0 * same i 0 * r.eq 2 page +
    sum side < f.sides; (same part 1 * onSide side * r.eq 2 page + same part 2) * coarse [side, page, i]
  let onA ← define "weights on a" <| arr k < kinds, a < R.A;
    total (claims.map fun x => same k x.member * r.coef 1 * r.eq 1 x.number * x.overLanes lanes a)
  let byClaims ← define "weights on a" <| arr k < kinds, i < runs; sum a < R.A, b < run, card < c, j < n;
    same a (block * (run * i + b) + n * card + j) * linear.coef 1 * linear.eq 0 card * low [j] * middle [b] * onA [k, a]
  let onSquares ← define "k" (arr k < kinds; onSquares k); let onTotals ← define "k" (arr k < kinds; onTotals k)
  let byGrams ← define "k" (arr k < kinds; lanes.coef * (squares.coef 1 * onSquares [k] + linear.coef 1 * onTotals [k]))
  let kindOf ← define "kinds" <| arr a < 2 ^ R.labels.bits, k < kinds; same k ↑(kinds - 1) * same a R.labels.blank +
    total ((range (kinds - 1)).map fun (i : ℕ) => same k i * R.overChunks i fun address _ => same a address)
  let onValues (a : Ix) := total <| claims.map fun x => R.overChunks x.member fun address number =>
    let t := R.members[x.member]!
    sum card < c, j1 < t.J1, j2 < t.J2, row < t.rows; same a address * same number (t.J2 * j1 + j2) *
      r.coef * r.eq 0 card * r.eq 1 x.number * r.eq 3 row * x.weights [card, j1, j2, row]
  pure ⟨R, onPage, ← define "weights on addresses" <| arr part < 3, i < runs, a < 2 ^ R.labels.bits; same part 0 * same i 0 *
    onValues a + sum k < kinds; kindOf [a, k] * (same part 1 * byClaims [k, i] + same part 2 * byGrams [k])⟩

/-- **Step 3.** One sum-check takes all terms to one point on addresses, where M is the sum of onPage x eq(r, label).
That labels are one to one on live chunks is the commit proof's, so the coins for that test go unused. -/
def closeAddressed (terms : List Addressed) (labelled : ℕ) : O Unit := do
  if terms.isEmpty then return
  hint "addressed" terms
  let left := (← move (terms.map ({ Summand.dense ·.weights with byCard := false }))).left
  for (⟨R, onPage, _⟩, r) in terms.zip left do
    let w ← define "weights on pages" <| arr page < R.J1;
      sum i < onPage.shape[0]!, j < onPage.shape[1]!; r.eq 0 i * r.eq 1 j * onPage [i, j, page]
    let labels ← R.labels.labelsAt r.points[2]!
    addKnown (sum page < R.J1; r.coef * w [page] * labels [page])
  discard (point labelled (risk := 0))
end Readable
