-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The carry of implicit sums, and steps 1 and 2 of the run up to U (spec/LONG.md, sections 2 and 5). -/
import Protocol.Chain.Plan
import Protocol.Floats.Stage
namespace Readable.Chain
open List Model Bfloat
variable [M : Far]

def axesOf (kind : ℕ) : Axes := tokens ++ heads ++ if kind = 2 then coordinates else []
def unitOf (kind : ℕ) : ℕ := if kind = 2 then 179 + 133 else 179
/-- Limbs of 120 bits under the region's number, which are never committed. -/
def limbsOf (region kind : ℕ) : List Term := (range 4).map fun l => ⟨2 ^ (120 * l) / 2 ^ unitOf kind, [(
  { name := "limb", axes := axesOf kind, kind := .weight region (4 * kind + l) 0 0, reads := [region], bits := 120 },
  axesOf kind)]⟩
/-- **An implicit sum** over a row's pairs of weight x 1 (kinds 0 and 1, by curve) or of weight x value (kind 2).
No step but the carry takes a claim on it. -/
def implicitSum (kind region : ℕ) : P Atom := Atom.numbered
  { name := "implicit", axes := axesOf kind, kind := .pending, reads := [region], parts := limbsOf region kind }
/-- A layer's terms at one point: a(head, band) onM(m) (c0 x kinds 0 and 1 + c x kind 2), in units of the sums. Read as an
integer, this is the sum over the cards of two committed numbers, low + 2 ^ 512 high. -/
structure Fold where
  (a onM c0 c : Leaf) (low : Number)
def Fold.words (x : Fold) : List Number := [x.low, x.low.later]
/-- The residues c, which later primes read as integers. -/
def Fold.residues (x : Fold) : P Atom := vectorOn coordinates (x.c [·])
def Fold.numbers (x : Fold) (w : Ex) : P (List (Leaf × Number)) :=
  x.words.zipIdx.mapM fun (words, i) => return (← onNumber fun _ => w * twoPower ↑(133 + 512 * i), words)
/-- **The carry.** All claims have eq at one point on the rows. The numbers take their place. -/
def carry (region : ℕ) (s : LateClaim) (claims : List (Term × ℕ × ℕ)) : F LateClaim := do
  let (first, _, age) :: _ := claims | throw "no sums are carried"
  let rows := tokens ++ heads; let parted (t : Term) := t.factors.tail.partition (meets rows ·.2); let point := (parted first).1
  let vectors := (← get).vectors.toList; let n := curves.length
  let coinsOn (v : Axis) := (vectors.find? fun u => point.any (· == (u, [v]))).elim [] (·.point)
  let kind (t : Term) := (range 3).findIdx (t.factors.head!.1.parts == limbsOf region ·)
  require ((point.map (·.2)).isPerm (rows.map ([·])) ∧ tokens.all (fun v => coinsOn v ≠ [] ∧ 2 ^ (coinsOn v).length = v.size) ∧
    claims.all fun (t, _, k) => (parted t).1.isPerm point ∧ k = age ∧ (kind t < n ∨ kind t = 2) ∧
      [t.factors.head!.1.axes, t.factors.head!.2].all (· = axesOf (kind t))) "the sums aren't at one point"
  evaluable (claims.flatMap (·.1.factors.tail))
  let (low, high) := (tokens.reverse.flatMap coinsOn).splitAt (log2 g)
  let onBand ← eqArray high bands; let onHead := TermOf.vector ⟨1, point.filter (within ·.2 heads)⟩ heads
  let a ← define "on bands" (arr i < volume heads * bands;
    sum head < volume heads, band < bands; same i (bands * head + band) * onHead head * onBand [band])
  let weights (k : ℕ) (axes : Axes) (i : Ix) := total <| (claims.filter (kind ·.1 = k)).map
    fun (t, _) => TermOf.vector ⟨t.coef / 2 ^ unitOf k, (parted t).2⟩ axes i
  let c0 ← define "on totals" (arr j < n; total ((range n).map fun (k : ℕ) => same j k * weights k [] 0))
  let c ← define "on features" (arr d < volume coordinates; weights 2 coordinates d)
  let x : Fold := ⟨a, ← define "eq" (arr i < g; eqAt low i), c0, c, s.next⟩
  pure { s with next := s.next.later 2, numbers := s.numbers ++ (← x.numbers (← since age)), left := [a, x.onM, c0, c]
                unseen := unseen "folded numbers" (region, x) }
def carryRun (region : Option ℕ) : F (LateClaim → List (Term × ℕ × ℕ) → F LateClaim) := pure fun s claims => do
  let (sums, others) := claims.partition (region.isSome ∧ ·.1.factors.head!.1.kind matches .pending)
  let s ← others.foldlM (·.addMatrix) s
  region.elim (pure s) (carry · s sums)
/-- Of a stage that may carry a region's sums, while these tables are held open. -/
def carrying (region : Option ℕ) (held : List ℕ) : Lead := { run := carryRun region, held }
def foldOf (x : LateClaim) : Fold := ⟨x.left[0]!, x.left[1]!, x.left[2]!, x.left[3]!, { x.next with place := x.next.place - 2 }⟩

def checksSoFar : P ℕ := return (← lateFactors).elim 0 length
def moveLate (summands : List Summand) : F (List Reduced) := do let x ← move summands; age; pure x.left
/-- Each layer's keys (Region) and fold, and the low parts of the pairs' weights. -/
structure Folds where (all : List (Exactly Tensor × Fold)) (lows : Unseen)
/-- **Step 1.** All numbers return, and a sum-check leaves all terms the same weights on m. With W = c0 + keys, the terms are
(fold by key) x W, and for a second curve (its fold by key) x c1. A sum-check over (card, seat, layer, key) parts these.
Returns the coins of the numbers, what is left, the limbs of the weights on (m, piece), and those on (card, unit, band). -/
def byKeys (y : Folds) : F (List Coin × Reduced × Leaf × Leaf) := do
  let c ← cards; let folds := y.all.map (·.2); let back ← folds.mapM fun _ => coins
  hint "by rows" y
  let left ← moveLate (folds.zipWith (ys := back) fun x coin =>
    { dims := stacked [g], known := [([0], (coin * x.onM ·))], unknown := [([0], 1)] })
  let onBand ← define "on bands" <| arr card < c, seat < seats, layer < layers, band < bands; total <|
    (folds.zip left).mapIdx fun i (x, r) => same layer i * r.coef * x.a [digits [(seat, seats), (card, c), (band, bands)]]
  let both (axes : List ℕ) : Summand :=
    { dims := stacked [c, seats, layers, volume tokens], byCard := true, unknown := [(range 4, 1), (axes, 1)] }
  hint "by keys" (y, onBand, left.head!)
  let s :: second ← moveLate (([range 4, [2]].take curves.length).map both) | throw "keys"
  for t in second do addKnown (total (folds.mapIdx fun i x => t.coef 1 * t.eq 2 i * x.c0 [1]))
  let (onCurve, onAll) := if isTotal then ((s :: second).map (·.coef), 1) else ([1], s.coef)
  let highs ← curves.mapM fun hi => exactEntries [hi.length] (hi.map (↑))
  let products ← define "products" <| arr m < g, piece < curves.flatten.length; total <| curves.mapIdx fun k hi =>
    sum j < hi.length; same piece (↑(curves.take k).flatten.length + j) * left.head!.eq 0 m * highs[k]! [j] * onCurve[k]!
  pure (back, s, ← digitsOf products 42, ← define "on units" <| arr card < c, unit < units, band < bands;
    sum seat < seats, layer < layers; same unit (layers * seat + layer) * onAll * s.eq 0 card * s.eq 1 seat * s.eq 2 layer *
      onBand [card, seat, layer, band])
/-- **Step 2.** The folds by key are sums of 2 ^ (42 k) u(k). Sum-checks over (card, unit, band) and over (card, page, tile)
leave, by lot, weights on (card, unit, k, page), and weights on places. -/
def byTiles (T : Tiling) (lows : Unseen) (limbs : Leaf) (key : List Coin) (onUnit : Leaf) : F (List Leaf × Leaf) := do
  let c ← cards; let (low, high) := key.splitAt (log2 g); let onKey ← eqArray low g; let onBlock ← eqArray high bands
  hint "by bands" (lows, limbs, onKey, onBlock)
  let [first] ← moveLate [.dense onUnit] | throw "bands"
  let square ← given "tiles" [T.tiles.length, bands ^ 2 + 1] (.pick (T.tiles.map (·.elim 0 fun (a, b) => a * bands + b)).toArray)
  let summands : List Summand ← T.lots.mapM (m := P) fun lot => do
    let onTile ← define "on tiles at the band" <| arr page < lot.pages, tile < perPage; sum band < bands, block < bands;
      square [perPage * (lot.first + page) + tile, bands * band + block] * first.eq 2 band * onBlock [block]
    pure { dims := stacked (c :: onTile.shape), byCard := true, unknown := [(range 3, 1)]
           known := [([0], (first.coef * first.weights[0]! ·)), ([1, 2], onTile)] }
  hint "by tiles" (T, lows, limbs, onKey, first)
  let left ← moveLate summands
  pure (← (T.lots.zip left).mapM fun (lot, r) => define "on rows" <| arr card < c, unit < units, k < 3, page < lot.pages;
      r.coef * r.eq 0 card * r.eq 1 page * first.eq 1 unit * twoPower (42 * k),
    ← define "on places" (arr i < page; sum tile < perPage, j < g; same i (g * tile + j) * left.head!.eq 2 tile * onKey [j]))
/-- The term on W parts by layer. gain is what it has gained since its sum-check. -/
def claimOnKeys (keys : Tensor) (x : Fold) (layer : ℕ) (s : Reduced) (gain : Ex) : F Unit := do
  let c ← cards
  let onHead ← define "on heads" <| arr head < volume heads;
    sum seat < seats, card < c; same head (c * seat + card) * gain * s.coef 1 * s.eq 1 seat * s.eq 0 card * s.eq 2 layer
  let onTokens ← (tokens.reverse.zip ((tokens.reverse.map (log2 ·.size)).splitLengths s.points[3]!)).mapM
    fun (v, point) => do knownOn [v] (← eqArray point v.size)
  let point := onTokens.foldl (fun (a : Tensor) v => a * v) (← vectorOn heads (onHead [·]))
  addTerms ((point * ((← knownOn [] fun _ => x.c0 [0]) + keys)).summed point.axes).terms
def primeRun (T : Tiling) (y : Folds) : F (LateClaim → List (Term × ℕ × ℕ) → F LateClaim) := do
  let (back, s, limbs, onUnit) ← byKeys y; let age ← checksSoFar
  let (onRows, onPlace) ← byTiles T y.lows limbs s.points[3]! onUnit; let later ← checksSoFar
  for ((keys, x), i) in y.all.zipIdx do claimOnKeys keys.get x i s (← since age)
  pure fun x claims => do
    let gain ← since 0; let numbers ← (y.all.zip back).flatMapM (m := P) fun (z, coin) => z.2.numbers (-(gain * coin))
    let gain ← since later; let b ← define "weights" (arr i < page; gain * onPlace [i])
    let x := { x with numbers := x.numbers ++ numbers, cells := onRows.map (·, b, g * largest KL.Far.curve * 2 ^ 42)
                      left := [limbs], unseen := unseen "cells" (T, y.lows, limbs) }
    claims.foldlM (·.addMatrix) x
def priming (T : Tiling) (y : Folds) (held : List ℕ) : Lead :=
  { run := primeRun T y, size := largest (700 :: y.all.map (·.1.get.size)) + 2 * (volume heads).size + 500
    returns := y.all.flatMap (·.2.words), held }
/-- **The prime's stage.** The late closing takes the terms on u like those on integer weights. Root C takes U, the fold of u
over cards, units, limbs and pages, and the term moves to it. Its weights are advice, so it rides the next opening. -/
def primeStage (T : Tiling) (y : Folds) (held : List ℕ) : L OnCells := do
  require (y.all.length = layers ∧ (← get).carried.isEmpty ∧ (← getThe Stages).copies.all (·.source.isNone)) "not ready"
  let ([], (_, some (late, cells)), sheet, [U]) ← exactStageWith { named := [], stays := (· ∈ held) } (pure ())
    (priming T y held) [page] | throw "prime"
  let c ← cards; let limbs := late.left.head!
  let n := page / c; fixed U; sheet.hold
  let rider : Rider := ⟨.dense (arr card < c, i < n; cells.head!.2 (n * card + i)), .inr (.inr (.inr U))⟩
  modify fun s => { s with riders := s.riders ++ [rider] }
  let onRows ← define "on rows" <| arr card < c, unit < units, k < 3, page < T.pages; total <| T.lots.zipIdx.map fun (lot, j) =>
    sum i < lot.pages; same page (lot.first + i) * cells[j]!.1 (digits [(card, c), (unit, units), (k, 3), (i, lot.pages)])
  pure ⟨limbs, U, (onRows [·, ·, ·, ·]), sheet⟩
end Readable.Chain
