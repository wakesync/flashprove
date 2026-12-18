-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Weights in tiles (spec/HIDING.md, section 6). Where a tensor lies is the model's word, or public if its bound is small. -/
import Protocol.Hiding.Bounds
import Protocol.Layout
namespace Readable
open List Model

def Axis.full (a : Axis) : Bool := a.masks.isEmpty && a.size = 2 ^ log2 a.size
def bitsOfAxes (axes : Axes) : ℕ := (axes.map (log2 ·.size)).sum
/-- How a tensor's index parts into card, place and word of 512 entries. -/
structure Tiled where
  /-- Its line begins at the axis with that number. -/
  (name : String) (part : ℕ) (axes : Axes) (line : ℕ)
  /-- The axes of a line that lie in a word, at least with their low bits, and those among the places. -/
  (inWord above : Axes)
  /-- If no axis is the card, the cards may have runs of an axis of rows. -/
  shared : Option (Axis × Axis)
  /-- The lowest first. -/
  places : Axes
  /-- The bits of its tiles, or 0 for a public place. Three digits in tiles are two tensors, the second with a scale. -/
  (tile : ℕ) (scale : ℕ := 1)
deriving Inhabited, DecidableEq
def Tiled.bits (s : Tiled) : ℕ := bitsOfAxes s.places
def Tiled.byCard (s : Tiled) : Bool := s.axes.head!.isCard
/-- It counts runs of so many entries. -/
def Axis.high (a : Axis) (run : ℕ) : Axis :=
  { name := a.name ++ "^", size := ceilDiv a.size run, masks := a.masks.map (·.coarser run) }
/-- The author picks the tiles, and the order of the axes that bounds don't fill, alike in all layers. -/
def tiled (p : Parameters) (w : Shape) (part : ℕ) : List Tiled :=
  let key := if w.name.startsWith "layer" then .ofList (w.name.toList.dropWhile (· ≠ '/')).tail else w.name
  let picks := (p.tiles.lookup s!"tiles/{key}").getD []; let tile := picks.head!; let order := picks.tail
  let axes := w.rows ++ w.columns; let line := axes.length - w.line; let c := p.cards; let byCard := axes.head!.isCard
  let rows := ((axes.take line).drop byCard.toNat).filter (·.size > 1); let columns := (axes.drop line).filter (·.size > 1)
  let low := (columns.tails.find? fun l => l.all (·.full) ∧ volume l ≤ 512).get!; let fit := 512 / volume low
  let others := columns.take (columns.length - low.length); let cut := others.getLast?.filter fun _ => fit > 1
  let above := others.take (others.length - cut.toList.length) ++ (cut.filter (·.size > fit)).toList.map (·.high fit)
  let shared := ((rows.filter (·.isCard) ++ rows).find? fun a => !byCard ∧ a.full ∧ c ∣ a.size).map fun a =>
    (a, { name := a.name ++ "~", size := a.size / c })
  let places := (rows.map fun a => (shared.toList.lookup a).getD a) ++ above
  let (full, loose) := (places.reverse.filter (·.size > 1)).partition (·.full)
  let places := full ++ order.map (loose[·]!)
  let s : Tiled := { w with part, axes, line, inWord := cut.toList ++ low, above, shared, places, tile }
  if !order.isPerm (range loose.length) then [] else if tile > 0 ∧ w.bits = 24 then [s, { s with scale := 2 ^ 16 }] else [s]

structure Tree where
  (tensors : List (Tiled × ℕ)) (areas : List Area) (rows : ℕ) (first : ℕ := 0)
deriving DecidableEq
def Tree.kept (T : Tree) : Kept := { T with stack := 0, tensors := [], tiling := T.areas }
def Tree.on (T : Tree) (x : Area) : List (Tiled × ℕ) := T.tensors.filter (·.1.tile = x.tile)
/-- An area for each size of tiles (bits, rows) that a tensor has. -/
def areasOf (name : String) (places : ℕ) (tensors : List (Tiled × ℕ)) (first : ℕ) : List (ℕ × ℕ) → List Area
  | [] => []
  | (tile, rows) :: budget =>
    let x : Area := ⟨s!"{name}/tiles{tile}", tile, first, rows, places, (tensors.filter (·.1.tile = tile)).map (.map (·.bits) id)⟩
    let x := if tile = 0 then { x with rows := ceilDiv x.starts.2 places } else x
    if x.tensors.isEmpty then areasOf name places tensors first budget
    else x :: areasOf name places tensors (first + x.rows) budget
/-- The author gives a tree its rows of tiles. Those for public places follow. -/
def layTree (p : Parameters) (name : String) (weights : List Shape) : Tree :=
  let budget := (((p.tiles.lookup s!"rows/{name}").getD []).toChunks 2).map fun x => (x[0]!, x[1]!)
  let tensors := (weights.zipIdx.flatMap (tiled p).uncurry).zipIdx
  let areas := areasOf name (2 ^ 28 / p.cards / 512) tensors 0 (budget ++ [(0, 0)])
  { tensors, areas, rows := ceilDiv (areas.map (·.rows)).sum p.cards }
def Tree.fits (T : Tree) : Bool := (T.areas.map (·.tile)).Nodup ∧ (∀ x ∈ T.areas, 2 ^ x.tile ∣ x.places ∧ x.rows ≤ 1024) ∧
  ∀ s ∈ T.tensors, s.1.tile ∈ T.areas.map (·.tile) ∧ (s.1.tile = 0 ∨ s.1.tile < s.1.bits)
def TileClaim.add (x : TileClaim) : O Unit := modify fun s => { s with tileClaims := x :: s.tileClaims }

/-- A public term on some of these axes, times a secret on all. Axes fill their rounds, and the term is 0 past their ends. -/
def weighedOn (t : Term) (axes : Axes) (byCard : Bool) : Summand :=
  let (own, numbers) := ((bare axes).zipIdx.filter fun (a, _) => !a.full ∨ a ∈ t.vars).unzip
  { byCard, dims := stacked (axes.map (2 ^ log2 ·.size)), unknown := [(range axes.length, 1)]
    known := [(numbers, fun is => .overAll (sizes own) fun js => product (is.zipWith same js) * t.value (own.zip js))] }
namespace Tiled
variable (s : Tiled) (cards : ℕ)
def long : Axes := (s.axes.drop s.line).filter (·.size > 1)
def pad : Axis := axis "pad" (2 ^ (9 - bitsOfAxes s.inWord))
def columns : Axes := s.long.take (s.long.length - s.inWord.length) ++ s.pad :: s.inWord
def front : Axes := (s.axes.take s.line).take s.byCard.toNat
def cardAxis : Axis := if s.byCard then { s.axes.head! with masks := [] } else axis "its card" cards
/-- The axes that the tensor itself lacks. -/
def news : Axes := s.pad :: axis "its card" cards :: s.shared.toList.map (·.2) ++
  bare (s.above.drop (s.long.length - s.inWord.length))
end Tiled
/-- **A claim on a tensor in tiles.** Its weights on a line go in the sum-check over columns; a short line is padded to a word.
The others, with eq on the line's places, go in the one over the tensor's places. -/
def Tree.claimOn (T : Tree) (x : Term) : P TileClaim := do
  let (w, vs) := x.factors.head!
  let .weight _ part .. := w.kind | throw "no weights"
  let pieces := T.tensors.filter (·.1.part = part); let s := pieces.head!.1; let (rows, line) := s.axes.splitAt s.line
  let (onLine, onRows) := (x.weights.partition fun f => meets (bare s.long) (variablesOf f)).map flatten flatten
  let c ← cards; let card := s.cardAxis c; let places := card :: s.places.reverse
  require (!pieces.isEmpty ∧ vs = w.axes ∧ s.axes = w.sized ∧ (s.byCard → sizes (rows.take 1) = [c]) ∧ (bare places).Nodup ∧
    (s.news c ++ x.vars).Nodup ∧ splits x.factors.tail [(bare rows, onRows), (bare line, onLine)]) "a weight ties axes"
  evaluable (onLine ++ onRows)
  let factor (axes : Axes) (entry : List Ix → Ex) : P Factor := return (← knownOn (bare axes) entry, bare axes)
  let first ← (TermOf.under ⟨1, (← factor [s.pad] (same ·.head! 0)) :: onLine⟩ s.long).again
  let second ← pieces.mapM fun (y, n) => return (n,
    ← (TermOf.under ⟨x.coef * y.scale, onRows⟩ (rows ++ line.filter (·.size = 1) ++ s.above)).again)
  let onCard ← match s.shared with
    | none => factor [card] fun i => if s.byCard then 1 else same i.head! 0
    | some (a, run) => if a ∉ variablesOf onRows then factor [] 1 else
      factor [a, card, run] fun i => same i[0]! (run.size * i[1]! + i[2]!)
  let more := [onCard, ← factor s.above 1]
  let second := second.map fun (n, t) => (n, weighedOn { t with factors := t.factors ++ more } places true)
  pure ⟨T.kept.tiles, weighedOn first (s.front ++ s.columns) s.byCard, second, [], s.byCard,
    (s.above.map (second.head!.2.known.head!.1.idxOf <| places.idxOf ·)).zip
      ((stacked (s.above.map (2 ^ log2 ·.size)) 9).map fun d => (d.first, d.size))⟩
def Tree.claim (T : Tree) (x : Term) : O Unit := do (← T.claimOn x).add
/-- A claim onTile x onLow x onWord on rows of an area, from its row first on. onTile is on (card, row, tile of the row). -/
def Tree.claimRows (T : Tree) (x : Area) (first : ℕ) (onTile onLow onWord : Arr) : O Unit := do
  let c ← cards
  TileClaim.add ⟨T.kept.tiles, overColumns c onWord, [],
    [(x.first + first, x.summand c onTile.shape[1]! onLow.size [([0, 1, 2], onTile), ([3], onLow)])], true, []⟩

/-- **The commitment of a class**: trees in the order of their names, and then the words, so many on each card. -/
def laidClass [Outline] (p : Parameters) (oracles : List (String × List Shape)) : Frame × List Tree × Kept :=
  let c := p.cards; let trees := oracles.map fun (name, weights) => (name, layTree p name weights)
  let first (name : String) := c * ((trees.filter (·.1 < name)).map (·.2.rows)).sum
  let trees := trees.map fun (name, T) => { T with first := first name }
  let words := layTensors 0 (first "words") c (2 ^ 28 / c) 512 [(p.share / 512, 512, 8)]
  (frameOf (2 ^ 32) (2 ^ 28) (words :: trees.map (·.kept)), trees, words)
def layClass [Outline] (oracles : List (String × List Shape)) : P (Frame × List Tree × Kept) := do
  let p ← parameters; let (frame, trees, words) := laidClass p oracles
  require (512 * p.cards ∣ 2 ^ 28 ∧ trees.all (·.fits) ∧ words.fits p.cards (2 ^ 28 / p.cards) 512 ∧
    words.tensors.map (fun t => t.rows * t.pitch) = [p.share]) "tiles"
  pure (frame, trees, words)
end Readable
