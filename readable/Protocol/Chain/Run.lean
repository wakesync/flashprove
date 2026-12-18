-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The chain's run, from the term on u to the switch (spec/LONG.md, section 5, steps 2 to 7). -/
import Protocol.Chain.Net
import Protocol.Chain.Folded
import Protocol.Chain.Squares
namespace Readable.Chain
open KL List Model
variable [M : Far]

abbrev pushes : ℕ := M.setting.pushes
/-- The lengths of the tables of push i. Only the first push has two classes. -/
def lengths (i : ℕ) : List ℕ := let x := M.setting.push i; if i = 0 then [x.labels, x.others] else [x.labels]
/-- The push that push i serves. -/
def served (i : ℕ) : ℕ := if i = 2 then 0 else i - 1
/-- Labels lie in runs of 64, which go to the cards in turns. A card has so many runs of n labels. -/
def runs (n : ℕ) : ℕ := n / (64 * M.cards)
def degree (i : ℕ) : ℕ := (M.setting.push i).count + (lengths i).length
/-- A round of push i errs with chance degree / (2 ^ 127 - 2). All rounds together are to err with at most 2 ^ -(bits / 2), and
the least work gives each push a share like the root of its error. The rows take two neighbouring amounts of work. -/
def roundWork (i : ℕ) : ℕ → ℕ :=
  let bits := if isTotal then 250 else if g > 256 then 244 else 247
  let tries := g * ((range pushes).map fun j => Nat.sqrt (degree i * degree j * 2 ^ (bits - 190))).sum -- in units of 2 ^ -32
  fun m => tries.log2 - 32 + if (g + m + 1) * tries > 2 * g * 2 ^ tries.log2 then 1 else 0

/-- What steps 2 and 3 leave: the sums S, the bases' logarithms, and terms on S and on the starts, whose weights are the betas. -/
structure Start where
  (tiling : Tiling) (regions : List Region) (S : Sums) (limbs bases : Leaf) (terms : InG (List (OnBits × OnValues)))
/-- Beside these the rounds' exponents t on (m, push, half), and those of the first push's classes on (m, half). -/
structure Exponents where
  (limbs bases t other : Leaf)
def stack (name : String) (n : ℕ) (shape : List ℕ) (x : ℕ → List Ix → Ex) : P Leaf :=
  define name ⟨n :: shape, fun is => total ((range n).map fun j : ℕ => same is.head! j * x j is.tail)⟩
def Start.exponents (x : Start) (drawn : Array Leaf) : P Exponents := do
  let byRow ← (range g).mapM fun m => stack "exponents of a row" pushes [2] fun i h => drawn[pushes * m + i]! (0 :: h)
  pure { x with t := ← stack "exponents" g [pushes, 2] (byRow[·]!)
                other := ← stack "exponents of classes" g [2] fun m h => drawn[pushes * m]! (1 :: h) }
/-- In round (m, i) the table h of the states' sums by class and label is committed, and then t and t' are drawn. -/
def playRound (x : Start) (works : List (ℕ → ℕ)) : List Trees × Array Leaf → ℕ → P (List Trees × Array Leaf)
  | (trees, drawn), round => do
    let i := round % pushes
    let some own := trees[i]? | throw "trees"
    hint "table of a round" (x, drawn); let own ← own.commit; work (works[i]! (round / pushes))
    pure (trees.set i own, drawn.push (← exponents (lengths i).length (slack * degree i / (2 ^ 127 - 2 : ℕ))))
/-- **Step 4.** Returns also the pushes' trees. -/
def playRounds (x : Start) : P (Exponents × List Trees) := do
  require ((range pushes).all fun i => (lengths i).all (64 * M.cards ∣ ·)) "tables of labels"
  let trees ← (range pushes).mapM fun i => Trees.new ((lengths i).sum / M.cards)
  let (trees, drawn) ← (range (pushes * g)).foldlM (playRound x ((range pushes).map roundWork)) (trees, #[])
  pure (← x.exponents drawn, trees)

/-- The pieces wait for the switch. Returns those with the tables. -/
def openTrees (all : List Trees) : T (List (List Table)) := do
  let pieces ← repeatTrees all
  modifyGet fun s => (pieces.map (·.map (·[2]!)), { s with pieces := s.pieces ++ pieces.flatten.flatten })
namespace Exponents
variable (x : Exponents) (i : ℕ)
def undo (J : ℕ) (lo : Leaf) : W Leaf := exp "undo" <| arr m < g, e < 256 * J; -sum k < 3, j < J, w < 256;
  same e (256 * j + w) * x.bases.halves [k] * x.limbs [m, j, k] * lo [j, w]
def powers (n : ℕ) (listed : Leaf) : W Leaf := exp "powers" (arr m < g, v < n; x.t.halves [m, served i] * listed [v])
/-- 1 / step at the first labels of push i, on (m, label), and the number of these. For the first push it undoes the powers
of the bases; for others it is z ^ phi, with the z of the push that is served. -/
def undoSteps : P ((Ix → Ix → Ex) × ℕ) := do
  if i = 0 then
    let J := curves.flatten.length; let undo ← x.undo J (← dense [J, 256] ((replicate J Far.curve).flatten.map (↑)))
    return ((undo [·, ·]), 256 * J)
  let n := (lengths i).sum; let phi := (range n).map (M.setting.push i).phi; let values := phi.eraseReps.mergeSort
  let pick ← given "map" [n, values.length] (.pick (phi.map values.idxOf).toArray)
  let powers ← x.powers i values.length (← dense [values.length] values)
  pure (fun m e => sum v < values.length; pick.integers [e, v] * powers [m, v], n)
def byWord : W Leaf := exp "by word" (arr m < g, word < 64; x.t.halves [m, i] * indexAt word)
def byRun : W Leaf := exp "by run" <| arr m < g, run < M.cards * runs (lengths i).sum;
  total <| ((lengths i).zip (starts (lengths i))).mapIdx fun kind (n, start) => sum r < n / 64; same run (↑(start / 64) + r) *
    (x.t.halves [m, i] * indexAt ((M.setting.push i).lift + 64 * r) + .number kind * x.other.halves [m])
/-- On (m, push, t or t', half). -/
def all : P Leaf := do
  feed (← define "exponents" <| arr m < g, i < pushes, which < 2, h < 2;
    same which 0 * x.t [m, i, h] + same which 1 * same i 0 * x.other [m, h])
end Exponents
/-- **Step 5**, once the trees are tested. The rounds of push i have added h (1 + factor), with factor = z ^ (label + lift)
z' ^ class / step. A sum-check over (card, m, run, word) brings this to weights on the pairs of each group of 32 tables. -/
def sumTables (x : Exponents) (i : ℕ) (groups : List Table) : G (List Switched) := do
  let c := M.cards; let all := runs (lengths i).sum; let (undo, n) ← x.undoSteps i; let first := runs n
  require (64 * c ∣ n ∧ n ≤ (lengths i).head!) "the curves' labels"
  let byWord ← x.byWord i; let byRun ← x.byRun i
  let factors ← define "factors" <| arr m < g, card < c, run < first, word < 64;
    byRun [m, c * run + card] * byWord [m, word] * undo m (64 * (c * run + card) + word)
  let later (j : List Ix) := byRun [j[0]!, c * (first + j[1]!) + j[2]!]
  let parts := filter (·.2.1 > 0) [(0, first, [([1, 0, 2, 3], (factors ·))]), (0, all, []),
    (first, all - first, [([1, 3], (byWord ·)), ([1, 2, 0], later)])]
  hint "tables" (groups, parts.map (·.1))
  let left := (← moveG (parts.map fun (_, n, known) =>
    { dims := (stacked [c, g, all, 64]).set 2 ⟨n, 6⟩, byCard := true, known, unknown := [(range 4, 1)] })).left
  let r := left.head!; let (low, high) := r.points[1]!.splitAt 5
  let onRun ← define "on runs" <| arr run < all;
    total (parts.zipWith (fun ((start : ℕ), n, _) s => sum j < n; same run (start + j) * s.coef * s.eq 2 j) left)
  let low ← eqArray low 32; let high ← eqArray high groups.length
  groups.zipIdx.mapM (m := P) fun (group, (k : ℕ)) => do
    let onGroup ← define "on a group" (arr card < c; r.eq 0 card * high [k])
    switched group (arr card < c, s < 32, run < all, word < 64; onGroup [card] * low [s] * onRun [run] * r.eq 3 word)
      (fun j => 64 * j[2]! + j[3]!) (·[1]!)
def sumAll (x : Exponents) (groups : List (List Table)) : G (List Switched) :=
  groups.zipIdx.flatMapM fun (own, i) => sumTables x i own

/-- The ends Y of each lot are a piece of a binary root. A root takes pieces up to a bound. -/
def hashEnds (x : Tiling) (values : Valued) : T (List Table) := do
  let mut all := []; let mut waiting := []
  for lot in x.lots do
    let y ← piece "Y" (units * lot.pages * page); hint "ends" (y, lot, values)
    if waiting ≠ [] ∧ ((y :: waiting).map (·.places)).sum > 42000000 then waitingRoot [] waiting; waiting := []
    all := all ++ [y]; waiting := waiting ++ [y]
  waitingRoot [] waiting; pure all
/-- **Step 7.** One sum-check over places gives the terms on each Y the same weights there. -/
def mergePlaces (terms : List (Table × List OnValues)) : G (List Switched) := do
  hint "ends by place" terms
  let moved ← moveG ((terms.flatMap (·.2)).map fun (_, w) => { dims := [⟨page, 0⟩], known := [([0], w)], unknown := [([0], 1)] })
  let sizes := [page / 2048, 64, 32]
  let onPlace : OnPages ← (stacked sizes).mapM (m := W) fun d => eqArray (d.point moved.point) d.size
  (terms.zip ((terms.map (·.2.length)).splitLengths moved.left)).mapM (m := P) fun ((Y, own), left) => do
    let pages ← define "on pages"
      ⟨own.head!.1.map (·.size), fun is => total (own.zipWith (fun (w, _) r => r.coef * w.entry is) left)⟩
    switched Y ⟨pages.shape ++ sizes, fun is => pages (is.take 3) * onPlace.entry (is.drop 3)⟩
      (fun is => digits (is.zip (pages.shape ++ sizes.dropLast)).tail) (·.getLast!)
/-- One over (k, b) gives those on the sums one weight on a pair's bits, which is returned too. -/
def mergeBits (terms : List OnBits) : G (List Switched × Arr) := do
  hint "sums by bit" terms
  let left := (← moveG (terms.map fun x =>
    { dims := stacked x.onBit.shape, known := [([0, 1], x.onBit)], unknown := [([0, 1], 1)] })).left
  (·, left.head!.weights[1]!) <$> (terms.zip left).mapM (m := P) fun (x, r) => do
    let n := x.sums.table.J2; let low ← eqArray (x.point.take 5) 32; let high ← eqArray (x.point.drop 5) n
    let pages ← define "on pages" <| arr card < M.cards, unit < units, k < x.sums.ks, page < x.lot.pages;
      r.coef * r.eq 0 k * x.onPage.entry [card, unit, page]
    switched x.sums.table ⟨pages.shape ++ [n, 32], fun j => pages (j.take 4) * high [j[4]!] * low [j[5]!]⟩
      (fun j => n * x.sums.row x.lot j[1]! j[2]! j[3]! + j[4]!) (·[5]!)
/-- G's steps from S' on, given the terms on the rounds' tables. -/
def ending (x : Start) (S' : Sums) (Y : List Table) (tables : InG (List Switched)) : G Switch := do
  let (onBits, betas) := x.terms.get.unzip
  let (onBits', onEnds) := (← S'.powerRules none (valued "ends" (x.tiling, Y)) x.tiling).unzip
  let ends ← mergePlaces (Y.zip (betas.zipWith ([·, ·]) onEnds)); let (sums, onBit) ← mergeBits (onBits ++ onBits')
  lastOfG (tables.get ++ ends) sums onBit

/-- **Steps 2 and 3.** The sums S of u, whose fold is that of U; then the bases, in a toss of their own, and the starts. -/
def starting (x : Tiling) (regions : List Region) (cells : OnCells) : T Start := do
  let S ← newSums x 3 96; hint "sums of u" (x, regions, S, cells.limbs)
  waitingRoot [S.table] [(← get).poolTable]
  let onPlace ← S.join x cells.onRows
  claim cells.U fun U => sum p < page; onPlace [p] * U [p]
  let bits := (← get).work
  work bits; let bases ← exponents 3; newWork bits
  pure ⟨x, regions, S, cells.limbs, bases, ← inG (S.powerRules bases (valued "starts" (x, regions, cells.limbs, bases)) x)⟩
/-- **Step 6**, over p. The sums S' are those of e, and the link takes the term on e. -/
def sumEnds (x : Start) (t : Leaf) : T (Sums × OnPairs) := do
  let S' ← newSums x.tiling 2 120; hint "sums of e" (x, S', t)
  waitingRoot [S'.table] []
  let onCard ← coinsByCard []; let onUnit ← coins units; let onHalf ← coins 2; let onPage ← coins x.tiling.pages
  let onPlace ← S'.join x.tiling fun card unit k page => onCard [card] * onUnit unit * onHalf k * onPage page
  pure (S', ← link x.tiling x.regions ⟨fun card unit => onCard [card] * onUnit unit, onHalf, onPage, (onPlace [·]), t⟩)
/-- After the rounds the term on the states is beta x Y, and the sums S' are the logarithms of Y's products. -/
def runFrom (x : Start) : T (List Table × End × OnPairs) := do
  let (rounds, trees) ← playRounds x; let t ← rounds.all
  let tables ← inG (sumAll rounds (← openTrees trees))
  let Y ← hashEnds x.tiling (valued "last states" (x, rounds))
  let (S', linked) ← sumEnds x t
  pure ([x.S.table, S'.table], ← switch (← inG (ending x S' Y tables)).get (← get).pieces, linked)
/-- **The run**, with masks for 54 sum-checks a lot. Returns the tables S and S', which later stages close, G's end, and the
link's weights. -/
def run (x : Tiling) (regions : List Region) (cells : OnCells) : L (List Table × End × OnPairs) := do
  let K := M.setting; require (K.first ≤ 2 ^ 18 ∧ K.second ≤ 2 ^ 17 ∧ K.offset ≤ 2 ^ 18) "labels"
  let masks := roundUp (54 * 130 * x.lots.length + 1024) (32 * M.cards)
  (starting x regions cells >>= runFrom).run' (← beginThird masks (if isTotal then 18 else 13))
end Readable.Chain
