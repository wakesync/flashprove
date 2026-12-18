-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets: every entry of a committed array lies in a public range (spec/PROTOCOL.md, section 13; counts as in ePrint 2018/380). -/
import Protocol.Sheet
namespace Readable
open KL List

/-- Binary trees of products over runs of 2 ^ depth leaves of a row. The running claim has the term weights x roots, summed over
the axes 0 to 3: card, point, row and root of the row. Each weight lists its axes. -/
structure Products where
  (points rows leaves depth : ℕ)
  weights : List (List ℕ × (List Ix → Ex))
  /-- 1 on the rows that count (in a class, not all), and what the last move left. -/
  (counts : Ix → Ex := 1) (last : Reduced := default)
  /-- The prover's name for the leaves, and the first of their points. -/
  (name first : ℕ := 0)
deriving Inhabited
/-- The roots give way to the products of their two children. A tree without depth only gets weights of the usual form. -/
def Products.summand (t : Products) (cards : ℕ) : Summand :=
  { byCard := true, dims := stacked [cards, t.points, t.rows, t.leaves / 2 ^ t.depth], known := t.weights
    unknown := replicate (min (t.depth + 1) 2) ([0, 1, 2, 3], 1) }
/-- The children are the new roots. Their weights are on card and point, on rows, and on the nodes of a row. -/
def Products.lowered (t : Products) (r : Reduced) : P Products := do
  let n := t.leaves / 2 ^ t.depth; let halves := r.coefs.length
  let onNode ← define "weights on nodes" <|
    arr i < halves * n; total (r.coefs.mapIdx fun half coef => sum j < n; same i (halves * j + half) * coef * r.eq 3 j)
  let weights := [([0, 1], fun is => r.eq 0 is[0]! * r.eq 1 is[1]!),
    ([2], fun is => r.eq 2 is[0]! * t.counts is[0]!), ([3], onNode)]
  pure { t with depth := t.depth - 1, weights, last := r }
def Products.onPoint (t : Products) (card point : Ix) : Ex := t.weights[0]!.2 [card, point]
def Products.onRow (t : Products) (row : Ix) : Ex := t.weights[1]!.2 [row]
def Products.onLeaf (t : Products) (i : Ix) : Ex := t.weights[2]!.2 [i]
/-- The nodes that the prover holds in one move, unless a single tree has more. -/
def atOnce := 1600000000
/-- Moves of as many of these trees (nodes, number) as fit. -/
def inMoves : (fuel : ℕ) → List (ℕ × ℕ) → List (List ℕ)
  | fuel + 1, due@(_ :: _) =>
    let (now, later, _) := due.foldl (init := ([], [], 0)) fun (now, later, held) (nodes, i) =>
      if held = 0 ∨ held + nodes ≤ atOnce then (now ++ [i], later, held + nodes) else (now, later ++ [(nodes, i)], held)
    now :: inMoves fuel later
  | _, _ => []
/-- The numbers of the trees (points, leaves at a point, depth) in each move: level by level, the largest trees first. -/
def treeMoves (trees : List (ℕ × ℕ × ℕ)) : List (List ℕ) := (range (trees.foldl (max · ·.2.2) 1)).reverse.flatMap fun level =>
  let due := (trees.zipIdx.filter (level ≤ ·.1.2.2 - 1)).sortBy (·.1.2.1 ≥ ·.1.2.1)
  inMoves due.length (due.map fun ((points, leaves, _), i) => (points * leaves / 2 ^ level, i))
def lowerTrees (trees : List Products) (now : List ℕ) : O (List Products) := do
  require (now.Nodup ∧ now.all (· < trees.length)) "trees"
  hint "children" (now.map (trees[·]!))
  let left := (← move (now.map (trees[·]!.summand (← cards)))).left
  trees.zipIdx.mapM fun (t, i) => if i ∈ now then t.lowered left[now.idxOf i]! else pure t
/-- Moves the terms down to the leaves. Any order serves. The caller owes weights x leaves. -/
def descendTrees (trees : List Products) : O (List Products) := do
  let trees ← (treeMoves (trees.map fun t => (t.points, t.rows * t.leaves, t.depth))).foldlM lowerTrees trees
  require (trees.all fun t => t.depth = 0 ∧ t.weights.map (·.1) = [[0, 1], [2], [3]]) "trees"
  pure trees

/-- The integers from least to most or, given a unit, the bf16 numbers between them that are multiples of 2 ^ -unit. -/
structure Values where
  (least most : ℤ) (unit : Option ℕ := none)
deriving DecidableEq, Inhabited
/-- Integers in the order of their residues, bf16 numbers as limbs. -/
def Values.listed : Values → List (List ℤ)
  | ⟨least, most, none⟩ =>
    let (negative, others) := ((range (most + 1 - least).toNat).map (least + ·)).partition (· < 0)
    (others ++ negative).map ([·])
  | ⟨least, most, some unit⟩ => ((range (2 ^ 16)).map limbsOf).filter fun limbs =>
    let x := limbs.foldr (· + 2 ^ 64 * ·) 0; least * 2 ^ 133 ≤ x ∧ x ≤ most * 2 ^ 133 ∧ 2 ^ (133 - unit) ∣ x
/-- Two points x. For bf16 numbers each has four more coins, which weigh the limbs. -/
structure SetPoints where
  (x : Ix → Ex) (onLimb : Option (Ix → Ix → Ex) := none)
deriving Inhabited
def Values.points (own : Values) (k : Coin) (anyLimbs : Bool) : P SetPoints := do
  if own.unit.isSome then return ⟨fun j => k (5 * j), some fun j l => k (5 * j + 1 + l)⟩
  if anyLimbs then return ⟨k.entry, none⟩
  let x ← made "points" k .points; pure ⟨(x [·]), none⟩
/-- One toss has the points of all sets. Products have at most so many factors. -/
def drawPoints (sets : List Values) (factors : ℕ) : P (List SetPoints) := do
  require (sets.length ≤ 1024) "sets"; newWork (← parameters).work; let line ← fresh
  let runs ← sets.mapM fun own => strings (if own.unit.isSome then 10 else 2) (.coins line) (errSets prime factors)
  (sets.zip runs).mapM fun (own, k) => own.points k (sets.any (·.unit.isSome))
/-- x - v on (point, value). -/
def SetPoints.less (x : SetPoints) (values : List (List ℤ)) : P Leaf := do
  let V ← given "numbers" (values.length :: if x.onLimb.isSome then [4] else []) (.dense values.flatten.toArray)
  define "differences" (arr j < 2, v < values.length; x.x j - x.onLimb.elim (V [v]) fun w => sum l < 4; w j l * V [v, l])
/-- One tree for each row, with these weights on (card, row). -/
def Products.whole (name rows leaves : ℕ) (on : Arr) : Products :=
  { name, points := 1, rows, leaves, depth := log2 leaves, weights := [([0, 2], on)] }
/-- The leaves 1 + b_k (x - v - 1) on the rows (point, k), set after set, and then ones. -/
def Products.claimBits (T : Products) (bits : Secret) (differences : List Leaf) (c w : ℕ) : P Unit := do
  let ones (first n : ℕ) := addKnown (sum card < c, row < 2 * w, v < n; T.onPoint card 0 * T.onRow row * T.onLeaf (first + v))
  let sizes := differences.map (·.shape[1]!)
  (differences.zip (sizes.scanl (· + ·) 0)).forM fun (d, (first : ℕ)) => do
    claim bits fun b => sum card < c, j < 2, k < w, v < d.shape[1]!;
      T.onPoint card 0 * T.onRow (w * j + k) * T.onLeaf (first + v) * (d [j, v] - 1) * b [card, k, first + v]
    ones first d.shape[1]!
  ones sizes.sum (T.leaves - sizes.sum)
/-- **The counts' side.** The bits b on (card, k, value) count how often a value v occurs; each set has x - v on (point, value).
Commits R_0 to R_w, and batches in that the b are bits, that R_w = 1 and R_k = R_(k+1)^2 T_k, with T_k the product over v of
1 + b_k (x - v - 1), and that R_0 is a product of n factors, n a power of two. Returns the tree whose leaves are
0 - factor; their number is even, so the product is the same. -/
def batchInCounts (bits : Secret) (differences : List Leaf) (w room n : ℕ) : O Products := do
  let sheet ← newSheet "powers"; let R ← sheet.add [2, w + 1]
  hint "powers" (R, differences, w, room)
  sheet.addPool (← parameters).pool; sheet.commit
  let first ← coinsByCard [2]; let steps ← coinsByCard [2, w]; let last ← coinsByCard [2]
  let (onValue, _) ← eqCoins room; let onBit ← coinsByCard [w]; let c ← cards
  let each (b : List Ix → Ex) := sum card < c, k < w, v < room; onBit [card, k] * onValue [v] * b [card, k, v]
  claim bits each 2; claim bits (-each ·)
  addKnown (sum card < c, j < 2; first [card, j])
  claim R fun R => -sum card < c, j < 2;
    first [card, j] * R [card, j, w] + last [card, j] * R [card, j, 0] + sum k < w; steps [card, j, k] * R [card, j, k]
  let all := [0, 1, 2] -- The summand is steps x R_(k+1)^2 x T_k.
  let step := { byCard := true, dims := stacked [c, 2, w], known := [(all, steps)], unknown := [(all, 2), (all, 1)] }
  hint "steps" w
  let r := (← move [step]).left[0]!
  let point (card j k : Ix) := r.eq 0 card * r.eq 1 j * r.eq 2 k
  claim R fun R => sum card < c, j < 2, k < w; r.coef 0 * point card j k * R [card, j, 1 + k]
  let onT ← define "weights on rows" <|
    arr card < c, row < 2 * w; sum j < 2, k < w; same row (w * j + k) * r.coef 1 * point card j k
  let trees ← descendTrees [.whole 0 2 n last, .whole 1 (2 * w) room onT]
  trees[1]!.claimBits bits differences c w; pure trees[0]!

/-- An array with so many rows on each card. Its own trees have at most 12 levels, and stop at 2 ^ 15 roots. -/
structure Member where
  (rows columns : ℕ)
def Member.depth (x : Member) : ℕ :=
  ((List.range 12).takeWhile fun d => 2 ^ (d + 1) ∣ x.columns ∧ x.rows * x.columns / 2 ^ d > 2 ^ 15).length
def Member.roots (x : Member) : ℕ := x.columns / 2 ^ x.depth
/-- Its roots are factors from first on. They lie by columns, if the circuit would else divide a long index by an odd number. -/
def Member.trees (x : Member) (name : ℕ) (factors : Products) (first : ℕ) : Products :=
  let place (row i : Ix) := if x.roots ≠ 2 ^ log2 x.roots ∧ x.rows > x.roots then x.rows * i + row else x.roots * row + i
  { x with name, points := 2, leaves := x.columns, depth := x.depth, weights := [
    ([0, 1], fun is => -factors.onPoint is[0]! 0 * factors.onRow is[1]!),
    ([2, 3], fun is => factors.onLeaf (first + place is[0]! is[1]!))] }
/-- **Sets.** Commits the counts, and draws two points x for each set. At the first and at the second, on each card, the product
of x - entry over all members equals that of (x - v)^count. Returns the points, and each member's trees, which the caller owes. -/
def batchInSets (members : List Member) (sets : List Values) : O (List SetPoints × List Products) := do
  let values := sets.map (·.listed); let room := 2 ^ log2 (values.map length).sum
  let w := Nat.size (members.map fun x => x.rows * x.columns).sum
  let sheet ← newSheet "counts"; let bits ← sheet.add [w, room]
  hint "counts" (bits, members, sets); sheet.commit
  let points ← drawPoints sets ((room + 1) * 2 ^ w)
  hint "leaves" (points, members, sets)
  let differences ← (points.zip values).mapM fun (x, values) => x.less values
  let roots := members.map fun x => x.rows * x.roots; let n := 2 ^ log2 (max roots.sum 2)
  let factors ← batchInCounts bits differences w room n
  let c ← cards -- The factors behind the roots are 1.
  addKnown (sum card < c, j < 2, i < n - roots.sum; -factors.onPoint card 0 * factors.onRow j * factors.onLeaf (roots.sum + i))
  return (points, (members.zipIdx 2).zipWith (fun (x, name) => x.trees name factors) (roots.scanl (· + ·) 0))
/-- Large trees are taken one point at a time. -/
def Products.apart (t : Products) : List Products := if 4 * t.rows * t.leaves ≤ 3 * atOnce then [t] else
  [0, 1].map fun (j : ℕ) => { t with points := 1, first := j, weights := ([0], (t.onPoint ·[0]! j)) :: t.weights.tail }
/-- At the leaves x - entry, with x on (point, row), the points' part is known. Returns the entries' weights on (card, row). -/
def Products.onEntries (t : Products) (x : Ix → Ix → Ex) : P Arr := do
  let c ← cards
  addKnown (sum card < c, j < t.points, row < t.rows, i < t.leaves; t.onPoint card j * t.onRow row * t.onLeaf i * x j row)
  pure (arr card < c, row < t.rows; -sum j < t.points; t.onPoint card j * t.onRow row)
end Readable
