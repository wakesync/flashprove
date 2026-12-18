-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof of a class tests of rows and words (spec/HIDING.md, section 6). -/
import Protocol.Hiding.Facts
import Protocol.CommitProof
namespace Readable.Menu
open List Model

/-- A run of an area's rows, with the set of each tensor that has one. -/
structure Chunk where
  (tree : Tree) (oracle : ℕ) (area : Area) (sets : List (Option Values)) (first rows : ℕ)
def chunks (T : Tree) (oracle : ℕ) (sets : List (String × Values)) (x : Area) : List Chunk :=
  let sets := (T.on x).map fun (s, _) => sets.lookup (s.name ++ if s.scale > 1 then "^" else "")
  let step := atOnce / (1024 * x.places)
  if sets.all (·.isNone) then [] else
    (range' 0 (ceilDiv x.rows step) step).map fun first => ⟨T, oracle, x, sets, first, min step (x.rows - first)⟩
/-- 1 on the tiles of tensor i. -/
def tileMarks (x : Area) : P (ℕ → Ix → Ex) := do
  if x.tile > 0 then let (hot, _) ← x.labels; return fun i tile => hot [i, tile]
  pure fun i tile => let (bits, n) := x.tensors[i]!; sum j < 2 ^ bits; same tile (↑(x.starts.1.lookup n).get! + j)
namespace Chunk
variable (y : Chunk)
def along : ℕ := y.area.places / 2 ^ y.area.tile
/-- A row for each tile. -/
def member : Member := ⟨y.rows * y.along, 512 * 2 ^ y.area.tile⟩
def claimLeaves (points : Ix → Ix → Ex) (t : Products) : O Unit := do
  require (t.last.coefs.length = 2 ∧ t.last.points[3]!.length = 8 + y.area.tile) "leaves"
  let onTile ← define "on tiles" (← t.onEntries points)
  let (low, high) := t.last.points[3]!.splitAt 8; let onPair ← eqArray low 256
  let onWord ← define "on words" <| arr e < 512; sum i < 256;
    onPair [i] * (same e (2 * i) * t.last.coef 0 + same e (2 * i + 1) * t.last.coef 1)
  y.tree.claimRows y.area y.first (arr card < onTile.shape[0]!, row < y.rows, k < y.along; onTile [card, y.along * row + k])
    (← eqArray high (2 ^ y.area.tile)) onWord
/-- A tile's points are those of its tensor's set. Where it has none, all nodes are 0, and 1 stands for their product. -/
def marked (points : Values → SetPoints) (t : Products) : P (Products × (Ix → Ix → Ex)) := do
  let hot ← tileMarks y.area; let sets := y.sets.reduceOption.eraseDups; let n := y.area.tiles
  let marks ← sets.mapM fun own => define "marks" <|
    arr tile < n; total ((y.sets.zipIdx.filter (·.1 = some own)).map (hot ·.2 tile))
  let used ← define "used" (arr tile < n; total (marks.map (· [tile])))
  let x ← define "points" (arr j < 2, tile < n; total (marks.zipWith (fun m own => m [tile] * (points own).x j) sets))
  let tile (row : Ix) := ↑(y.first * y.along) + row; let counts row := used [tile row]
  addKnown (sum card < (← cards), j < 2, row < t.rows, i < t.leaves / 2 ^ t.depth;
    t.onPoint card j * t.weights[1]!.2 [row, i] * (1 - counts row))
  pure ({ t with counts, weights := t.weights ++ [([2], (counts ·.head!))] }, (x [·, tile ·]))
def counted : Counted :=
  ⟨y.member, y.oracle, fun points t => do let (t, x) ← y.marked points t; pure [(t, (y.claimLeaves x ·))]⟩
end Chunk

/-- All words by their place, but for the labels of tiles. Masks and the labels of pages are bits. -/
def rangeOf (name : String) : ℤ × ℤ := if name.startsWith "mask/" ∨ name.startsWith "pages" then (0, 1) else wordRange name
def tested (p : Parameters) : List (String × ℕ × ℕ) :=
  (p.words.filter fun (name, _) => rangeOf name = (0, 1) ∨ !name.contains "/tiles").sortBy (·.2.1 ≤ ·.2.1)
def allWords : P (List (String × Leaf × ℤ × ℤ)) := do
  (tested (← parameters)).mapM fun (name, _, n) => return (name, ← word name n, rangeOf name)

/-- 1 at the numbers of live tiles. A tile takes a run of an axis's entries, which are live if the first is. -/
def liveTiles (s : Tiled) : Arr :=
  let axes := s.places.zip (starts (s.places.map (log2 ·.size))) ++ (s.axes.removeAll s.places).map (·, 0)
  let run (a : Axis) (bit : ℕ) := if a ∈ s.places then min a.size (2 ^ (s.tile - bit)) else a.size
  arr number < 2 ^ (s.bits - s.tile); .overAll (axes.map fun (a, bit) => ceilDiv a.size (run a bit)) fun is =>
    same number ((axes.zipWith (fun (_, bit) i => (2 ^ (bit - s.tile) : ℕ) * i) is).sum) *
      product ((axes.zip is).flatMap fun ((a, bit), i) => a.masks.map (·.entry (run a bit * i)))
/-- Each live tile of a tensor has one place: at a random number, eq adds up over the tiles as over the live numbers. -/
def testTiles (T : Tree) (x : Area) : P Unit := do
  let coefs ← point x.tensors.length; let r ← point (x.bits - x.tile)
  let on ← x.onTiles (x.tensors.zipWith (·.2, ·.pow) coefs) r
  addKnown (sum tile < x.tiles; on [tile])
  ((T.on x).zip coefs).forM fun ((s, _), coef) => do
    let n := s.bits - s.tile; let eq ← eqArray (r.take n) (2 ^ n); let live ← define "live tiles" (liveTiles s)
    addKnown (-sum number < 2 ^ n; coef * eq [number] * live [number])
/-- Each live chunk has one page, and all other pages have the blank address. -/
def testPages (forms : List Paged) : P Unit := do
  let r ← point (largest (forms.map (·.bits)))
  forms.forM fun x => do
    require (0 < x.bits ∧ x.name.startsWith "pages") "labels"
    let coin ← coins; let eq ← eqArray (r.take x.bits) (2 ^ x.bits); let labels ← x.labelsAt (r.take x.bits)
    addKnown (coin * ((sum page < x.pages; labels [page]) - x.live (eq [·]) - eq [x.blank] * (.number x.pages - x.live 1)))
/-- Tests share eq weights by their length. -/
abbrev Testing := StateT (Assoc ℕ Arr) P
def weightsFor (n : ℕ) : Testing Arr := do
  let w ← (← get)[n]?.getDM (return (← eqCoins n 1).1); modify (·.insert n w); pure w
def testZero (n : ℕ) (e : Ix → Ex) : Testing Unit := do
  let k ← coins; let w ← weightsFor n; addKnown (sum i < n; k * w [i] * e i)
/-- A label's words and the total of its first one-hot are bits. A bit's two words add up to 1 if the tensor has the bit,
else to 2. -/
def testLabels (x : Area) : Testing Unit := do
  let (hot, number) ← x.labels; let n := x.tensors.length; let bits := x.bits - x.tile; let bit (e : Ex) := e * e - e
  let onTile ← weightsFor x.tiles; let any ← define "any tensor" (arr t < x.tiles; sum s < n; hot [s, t])
  let a ← coins n; let b ← coins; let c ← coinArray [bits, 2]; let d ← coins bits
  addKnown <| sum t < x.tiles; onTile [t] * ((sum s < n; a s * bit (hot [s, t])) + b * bit (any [t]) +
    (sum k < bits, e < 2; c [k, e] * bit (number [k, e, t]) + d k * number [k, e, t]) - (sum k < bits; 2 * d k) +
    total (x.tensors.mapIdx fun (i : ℕ) (bits, _) => sum k < bits - x.tile; d k * hot [i, t]))
/-- Bits are bits, masks are runs of ones, and a page's label has one-hots. -/
def bitTests (name : String) (n : ℕ) (x : Ix → Ex) : List (ℕ × (Ix → Ex)) :=
  (if rangeOf name = (0, 1) then [(n, fun i => x i * x i - x i)] else []) ++
  (if name.startsWith "mask/" ∧ n > 1 then [(n, fun i => x i * x 0 - x i), (n - 1, fun i => x (1 + i) * x i - x (1 + i))]
    else []) ++
  if name.startsWith "pages" then [(n / 2, fun i => x (2 * i) + x (2 * i + 1) - 1)] else []
/-- Some switches are on only with others. -/
def testWords (areas : List Area) (within : List (String × String)) : P Unit := StateT.run' (s := {}) do
  areas.forM testLabels
  (← allWords).forM fun (name, x, _) => (bitTests name x.shape.head! (x [·])).forM testZero.uncurry
  within.forM fun (part, whole) => do addKnown ((← coins) * (← newMask part 1).entry 0 * (1 - (← newMask whole 1).entry 0))
def firstTests (trees : List Tree) : P Unit := do
  let p ← parameters; newWork p.work
  trees.forM fun T => (T.areas.filter (·.tile > 0)).forM (testTiles T)
  testPages p.forms
def lastTests (trees : List Tree) (within : List (String × String)) : P Unit := do
  let p ← parameters; let runs := (p.words.map (·.2)).sortBy (·.1 ≤ ·.1)
  require ((runs.zip runs.tail).all fun (a, b) => a.1 + a.2 ≤ b.1) "runs of words overlap"
  newWork p.work; testWords (trees.flatMap (·.areas.filter (·.tile > 0))) within

/-- Sets, constraints and identities of words are stated of oracles in tiles. All else leans on the tests of words, and those of
the first toss lean on those of the second. -/
def proveTiled [Outline] (trees : List (ℕ × Tree)) (sets : List (String × Values)) (within : List (String × String))
    (stated : P (Array Tensor × Format)) : Readable.F Tie := do
  trees.forM fun (oracle, T) => T.register oracle
  let (identities, x) ← stated
  require (sets.all (·.2 ∈ x.sets) ∧ trees.all fun (oracle, T) =>
    oracle ∈ x.oracles ∧ oracle < x.advice ∧ T.tensors.length < 2 ^ 20) "oracles"
  let tiled := (x.oracles.flatMap fun oracle => (trees.lookup oracle).toList.flatMap fun T =>
    T.areas.flatMap (chunks T oracle sets)).sortBy (·.member.roots ≥ ·.member.roots)
  hint "class" (identities, x, trees, tiled)
  let copy ← prove x (tiled.map (·.counted) ++ (x.reading x.advice).map fun (w, range) => w.counted range)
    (trees.map fun (oracle, T) => (oracle, T.kept))
  firstTests (trees.map (·.2))
  identities.toList.forM fun a => do
    modify ({ · with vectors := #[] }); batchIn a ((a.axes.filter (·.size > 1)).map 0) [← fresh]
  lastTests (trees.map (·.2)) within; pure copy
end Readable.Menu
