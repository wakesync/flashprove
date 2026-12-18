-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Binary roots: commitment, closing sum-check, opening, and their weights at one point (spec/PROTOCOL.md, section 5). -/
import Protocol.ForProofs.BinaryCode
import Protocol.BinaryField
import Protocol.ForProofs.RootLayout
import Protocol.Oracle
namespace Readable
open KL List

/-! ## Commitment -/
/-- Weights on a root's folded row, as their sum under given weights on the cards and eq at a point. -/
abbrev RowWeights := (onCard : LeafE) → (point : List CoinE) → W LeafE
structure BinaryRoot extends RootLayout where
  tables : List Hashed
  (oracle : Codeword) (points : Leaf) (answers : LeafE)
  /-- How many positions are opened; the plan only prices the tosses. -/
  (opened : ℕ) (plan : FoldPlan)
  /-- The lengths of the rows on the islands, and the weights on them. -/
  folded : List (ℕ × RowWeights) := []
/-- Commits 64 rows, each with one word of every column of every card, and takes their values at some points of E.
The randomness covers the opened positions and the answers. -/
def commitRoot (tables : List Hashed) (folded : List ℕ) : P BinaryRoot := do
  let [n, opened, m] ← choice "root" | throw "binary code"
  let c ← cards; let tails := roundUp (ceilDiv (opened + 17) c) 64; let narrow := (← parameters).narrow
  let layout := layOut tails narrow tables folded; let plan := foldPlan n (c * layout.length) opened
  require (plan.fits ∧ layout.fits tails tables folded ∧ 0 < narrow ∧ 4 * opened ≤ n ∧ opened ≤ 1024 ∧ 4 ≤ m ∧ m ≤ 8)
    "binary code"
  hint "binary rows" (layout, tails, tables, folded)
  let oracle ← commit "binary root" n 64 ⟨c * layout.length, c * tails, 0, m, (0, 0)⟩ (narrow := true)
  toss 0
  let points ← drawE "outside points" m (plan.pointsRisk m)
  pure { layout with tables, oracle, points, opened, plan, answers := ← sendE "answers" (64 * m) (.answers oracle points) }

/-! ## The sum-check over E -/
structure OutcomeE where
  point : List CoinE
  /-- The factor that the summands have gained, the public terms, and the weights on the masks. -/
  (factor known : ExE)
  onMasks : LeafE
/-- A message binds three variables: it has the coefficients of X^a Y^b Z^c (number a + 3 b + 9 c), but for that of X Y Z.
This follows from the sum over the cube, to which in E only the coefficients with a, b, c > 0 add. Message k is masked by a
polynomial U_k of 27 masks and the cube sum of U_(k+1); mu is that of U_0. Other terms ride along as in the sum-check over p.
The caller may name further risks of the rounds. -/
def sumcheckE (messages bits : ℕ) (further : ℕ → ℚ≥0) : P OutcomeE := do
  hint "mu in E" ()
  let mu ← sendE "mu" 1
  toss bits
  let eps ← coinE riskE
  discard (strings 2 .own 0) -- Each of these tosses has three strings.
  let rounds ← (range messages).mapM fun k => do
    hint "round in E" (messages, k, eps)
    let h ← sendE "round" 26; toss bits
    let r ← (range 3).mapM fun i => coinE (if i = 0 then riskE 6 + further k else 0)
    hint "bound in E" r; pure (h, r)
  let point := rounds.flatMap (·.2)
  let inverse ← defineE "inverse" (arrE ; (← defineE "coins" (arrE ; productOfE (eps :: point))).power ↑(2 ^ 128 - 2 : ℕ))
  let exponents (n : ℕ) := [n % 3, n / 3 % 3, n / 9]
  let inCubeSum (first : ℕ) (t : Ix) := totalE (((range 27).filter (0 ∉ exponents ·)).map fun n => sameE t ↑(first + n))
  let weights ← rounds.zipIdx.mapM fun ((_, r), k) => do
    let w ← defineE "weights on unmasked" <| arrE m < 26; totalE (((range 27).erase 13).mapIdx fun i n => sameE m i *
      ((if 0 ∈ exponents n then 0 else productOfE r) - productE (r.zipWith (·.pow ·) (exponents n))))
    pure fun m : Ix => inverse [] * w [m] * productOfE (point.drop (3 * k + 3))
  let onMasks ← defineE "weights on elements in a row" <| arrE t < 27 * messages;
    inCubeSum 0 t * inverse [] * productOfE point - totalE (weights.mapIdx fun k w =>
      (sumE i < 13; sameE t (↑(27 * k) + i) * w i + sameE t (↑(27 * k + 14) + i) * w (13 + i)) +
      if k + 1 < messages then inCubeSum (27 * k + 27) t * w 0 else 0)
  let known := totalE (rounds.zipWith (fun (h, _) w => sumE m < 26; w m * h [m]) weights) - inverse [] * mu [0] * productOfE point
  pure ⟨point, inverse [] * eps, known, onMasks⟩

/-! ## Weights at a point -/
/-- The sum of weights on a block's words, under a factor on (card, j1, slice, run) and eq at a point on the rest. -/
abbrev BlockValue := WordBlock → (Ix → Ix → Ix → Ix → ExE) → List CoinE → W ExE
/-- A term of the binary claim on a table's words: a weight on the pair of rows times one on (card, j1, a, j2).
The latter is given as its sum under weights on the cards. Other weights (Protocol/Chain) come block by block. -/
structure RootTerm where
  onPair : Ix → ExE
  onPlace : (onCard : LeafE) → W (Ix → Ix → Ix → ExE)
  byBlock : Option BlockValue := none
/-- The sum of all terms' weights on the stream, under eq at the point r on the address. A unit divides all its parts. -/
def streamValue (root : BinaryRoot) (terms : Hashed → List RootTerm) (factor : ExE) : RowWeights := fun onCard r => do
  let firsts := root.firsts; let unit := root.unit; let units := ceilDiv firsts.getLast! unit
  let high ← eqE (r.drop (log2 unit))
  let onUnit ← defineE "eq on units" <| arrE u < units; totalE (root.parts.zipWith (fun (column, n) first =>
    sumE s < ceilDiv (64 * n) unit; sameE u (↑(first / unit) + s) * high [↑(64 * column / unit) + s]) firsts)
  let shares ← root.blocks.flatMapM fun b => do
    let t := b.table; let bits := b.size + b.width; let inUnit := unit / 2 ^ bits; let first : ℕ := b.address / 2 ^ bits
    let middle ← eqE ((r.take (log2 unit)).drop bits)
    let low ← eqE ((r.take bits).drop b.width); let onWord ← eqE (r.take b.width)
    let onBlock ← defineE "eq on blocks" <| arrE j1 < t.J1, m < b.slices, run < b.many; sumE u < units, j < inUnit;
      sameE (first + digits [(j1, t.J1), (m, b.slices), (run, b.many)]) (inUnit * u + j) * onUnit [u] * middle [j]
    (terms t).mapM fun term => do
      if let some value := term.byBlock then return ← value b (onCard [·] * onBlock [·, ·, ·] * factor) r
      let onSlice ← defineE "on slices" <| arrE j2 < t.J2, m < b.slices; sumE k < 2 ^ b.width, pair < t.rows / 2;
        sameE (b.first + 2 ^ b.width * m + k) (t.rows / 2 * j2 + pair) * onWord [k] * term.onPair pair * factor
      let share ← defineE "share of a block" <|
        arrE j1 < t.J1, run < b.many, j2 < t.J2; sumE m < b.slices; onBlock [j1, m, run] * onSlice [j2, m]
      let onPlace ← term.onPlace onCard
      pure (sumE j1 < t.J1, j2 < t.J2, run < b.many, i < 2 ^ b.size;
        onPlace j1 (b.a + 2 ^ b.size * run + i) j2 * share [j1, run, j2] * low [i])
  defineE "value of tables" (arrE ; totalE shares)

/-! ## Opening -/
/-- All weights on the folded row: minus the opening's, which are on the columns of the code, the tables' and the islands'. -/
def foldedWeights (root : BinaryRoot) (terms : Hashed → List RootTerm) (fold : OutcomeE) (cards : ℕ) (onColumn : Ix → ExE) :
    RowWeights := fun onCard point => do
  let opening ← defineE "value of an opening" <|
    arrE ; sumE card < cards, i < root.length; -(onCard [card] * eqAtE point i * onColumn (cards * i + card))
  let tables : ExE ← if root.tables.isEmpty then pure 0
    else (· []) <$> streamValue root terms fold.factor onCard (fold.point ++ point)
  let islands ← (root.islands.zip root.folded).mapM fun ((low, high), length, weights) => do
    let bits := log2 length - 6
    let onRoom ← eqE (point.drop bits)
    let factor ← defineE "factor of an island" <|
      arrE ; sumE h < 2; fold.factor * yPower h * onRoom [↑(low / 2 ^ bits) + (high - low) / 2 ^ bits * h]
    pure (factor [] * (← weights onCard (fold.point ++ point.take bits)) [])
  defineE "value of a root" (arrE ; opening [] + tables + totalE islands)
/-- The rows were folded under eq at the sum-check's point, and the folded row is committed. Opens positions in distinct cells
(spec/MACHINE.md, bitopen; the first t strings serve), and batches in that the folded row gives the folds of the columns and
of the answers. Returns the public terms and the weights on the folded row. -/
def openRoot (root : BinaryRoot) (terms : Hashed → List RootTerm) (fold : OutcomeE) : P (ExE × RowWeights) := do
  let n := root.oracle.n; let t := root.opened; let m := root.points.shape[0]!; let cards ← cards
  workForPositions t (cards * root.length) n
  let positions ← drawPositions (← rawStrings (cards * t) (root.plan.positionsRisk t)) n t (some (2 ^ Nat.log2 (n / t)))
  let columns ← query root.oracle positions
  toss (← parameters).work
  let eta ← coinsE "eta" t; let eta' ← coinsE "eta" m
  let known := (sumE q < t, row < 64; eta q * columns.asWords [q, row] * eqAtE fold.point row) +
    sumE s < m, row < 64; eta' s * root.answers [64 * s + row] * eqAtE fold.point row
  return (known, foldedWeights root terms fold cards fun j => (sumE s < m; eta' s * root.points.basisAt j s) +
    sumE q < t, position < n; eta q * positions.asParities [q, position] * basisAt j position)
end Readable
