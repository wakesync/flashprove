-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention on long requests (functions/planes/WHOLE.md; the function is KL.Every). A request lies on all cards, in runs of
positions. For attention a card takes its key heads instead, with all positions. Scores come in pieces that fit a stage. -/
import Protocol.Schedule
import KL.TenLimits
import KL.EveryBody
namespace Readable.Model.Long
open List
variable [M : Model] (G : KL.Ten.Longer)

def ownHeads : Axes := splitAxis "own" (dims.heads / M.cards) [2, 2]
def home := axis "home" M.cards
/-- A card's positions are whole segments of keys. The matrices name the card that takes a head. -/
@[reducible] def byTokens : Model := { M with
  spanAxes := [axis "high" (32 * M.spans / G.keys), axis "in_chunk" (G.keys / 128), axis "quarter0" 2, axis "quarter1" 2]
  heads := home :: ownHeads, rows := 320 }
@[reducible] def byHeads : Model := { M with spanAxes := piece :: M.spanAxes, heads := ownHeads, turned := true }
def keySpans : Axes := axis "keypiece" M.cards :: M.spanAxes.tail.map fun x => axis s!"key_{x.name}" x.size

/-- The tiles of a piece, the axes of its rows, and maps from these to the spans of the queries and of the keys.
Sums over across give a row's totals. A triangle has the map from its tiles to its rows, and the mark of later keys. -/
structure Tiles where
  (tile on across : Axes) (rows column : Tensor)
  triangle : Option (Tensor × Tensor) := none
deriving Inhabited
def Tiles.spread (x : Tiles) (a : Tensor) : Tensor := x.triangle.elim a fun (row, _) => (row * a).summed [x.on.getLast!]
def Tiles.gathered (x : Tiles) (a : Tensor) : Tensor := (x.triangle.elim a (·.1 * a)).summed (x.across ++ [key])
/-- The first chunk is read as one. -/
def firstTiles : R Tiles := do
  let n := G.chunk / 32; let row := axis "first_span" n; let column := axis "first_key_span" n
  let tile := axis "first_near" (triangle n).length
  let keys := (← mapOf [tile] [column] ((triangle n).map (·.2)) : Tensor) * (← mapOf [column] keySpans (range n))
  pure ⟨[tile], [row], [tile], ← mapOf [row] M.spanAxes (range n), keys.summed [column],
    some (← mapOf [tile] [row] ((triangle n).map (·.1)), ← laterKeys tile n)⟩
/-- Each segment with each one before it, in runs of so many. -/
def pairsIn (run : ℕ) : List (ℕ × ℕ) := (range (positions / G.keys / run)).flatMap fun r =>
  (range run).flatMap fun a => (range a).map fun b => (run * r + a, run * r + b)
/-- The segments from first up to last, each with its own keys (run = 0), or these pairs of segments. -/
def tiles (run first last : ℕ) : R Tiles := do
  let n := G.keys / 32; let row := axis "span_of_chunk" n; let column := axis "key_span_of_chunk" n
  let tile := axis "near" (triangle n).length
  let segments := if run = 0 then (range' first (last - first)).map fun c => (c, c) else (pairsIn G run).extract first last
  let listed := axis s!"{if run = 0 then "chunks" else s!"pairs{run}_"}{first}_{last}" (last - first)
  let placed (part : Axis) (spans : Axes) (segments : List ℕ) (x : Axis) (along : List ℕ) : R Tensor :=
    return ((← mapOf [listed, part] (spans.take 2) segments : Tensor) * (← mapOf [x] (part :: spans.drop 2) along)).summed [part]
  let rows ← placed (axis "part_of_chunk" 1) M.spanAxes (segments.map (·.1)) row (range n)
  let keys := placed (axis "key_part" 1) keySpans (segments.map (·.2))
  if run > 0 then return ⟨[listed, column, row], [listed, row], [column], rows, ← keys column (range n), none⟩
  pure ⟨[listed, tile], [listed, row], [tile], rows, ← keys tile ((triangle n).map (·.2)),
    some (← mapOf [tile] [row] ((triangle n).map (·.1)), ← laterKeys tile n)⟩

variable (name : String) (W : KL.Every.Widths) (exp : KL.Ints.Cells) (x : Tiles) (H : Projected)
/-- The scores of these tiles under this top. Returns the table, and by row the totals of mark, the weights and the values. -/
def scoresUnder (top : Tensor) (mark : Grid → Tensor) : R (Grid × Totals) := do
  let asKey (a : Tensor) := (x.column * a.rename position (keySpans ++ [key])).summed keySpans
  let (t, gap, weights) ← scoreCells name exp x.tile (pos :: heads) (if x.triangle.isSome then W.far else W.seam)
  let scores := (x.spread ((x.rows * H.q).summed M.spanAxes) * asKey H.k).summed (pair :: coordinate)
  if let some (_, later) := x.triangle then underCeiling t W.ceiling (x.spread (top - W.ceiling)) later scores gap
  else t.rule (top - scores - gap)
  pure (t, x.gathered (mark t), x.gathered weights, x.gathered (weights * asKey H.v))
/-- A later piece has its own top for each row and segment of keys, whole octaves under the row's top, such that some key is
within an octave of it. Its totals count with the weight for that many octaves, or not at all (dead). tops counts the keys at
the top. An octave is two units of the curve (a step in functions/ints/FUNCTION.md, "Past a chunk"). -/
def joinedPiece (J : KL.Ten.Join) (top : Tensor) : R (Grid × Grid × Totals) := do
  let keys := G.keys.size; let on (axes : Axes) := card :: slot :: x.on ++ axes
  let t ← table s!"{name}/tops" [slot] (x.on ++ heads) [] [query] pos (hashed := true) (align := 8)
    [("hot", J.weights.length), ("dead", 1), ("over", W.past), ("tops", keys), ("more", keys - 1)]
  let hot := (t "hot").bits
  t.zeroProduct (t "tops") (1 - hot.head!); t.zeroProduct (t "over") (1 - t "dead")
  rule (added hot + t "dead" - 1)
  let octaves := weighed ((range hot.length).map (↑)) hot + hot.length * t "dead" + t "over"
  let own ← stored s!"{name}/top" (top - 2 ^ (exp.cell + 1) * octaves) (on (query :: heads ++ [pos]))
  let (scores, marks, total, mix) ← scoresUnder name W exp x H own fun s => 2 ^ keys * s "top" + (s "code").bits.getLast!
  rule (marks - (2 ^ keys * t "tops" + 1 + t "more"))
  let total ← stored s!"{name}/total" total (on (query :: heads ++ [pos]))
  let mix ← stored s!"{name}/mix" mix (on (pos :: queryAxes))
  pure (scores, t, t "tops", weighed J.weights hot * total, weighed J.weights hot * mix)

/-- The pieces of a layer behind the first chunk, as (name, run, first, last): own segments, in a layer that rotates each with the
pairs inside their chunks, and in any other then the pairs of all segments. -/
def cuts (rotary : Bool) : List (List (String × ℕ × ℕ × ℕ)) × List (String × ℕ × ℕ × ℕ) :=
  let n := G.chunk / G.keys
  let cut (name : String) (run first : ℕ) (ends : List ℕ) := ((first :: ends).zip ends).mapIdx fun i y => (s!"{name}{i}", run, y)
  let own := cut "own" 0 n W.own; let pairs := (cut · · (n.choose 2) W.earlier)
  if rotary then (own.zipWith ([·, ·]) (pairs "inner" n), []) else (own.map ([·]), pairs "earlier" (positions / G.keys))
structure Shared extends Common where
  (warmth : Tensor) (stretch : ℤ) (opening : Tiles) (tiles : List ((ℕ × ℕ × ℕ) × Tiles))
/-- The public arrays that several layers read. Angles go by the position in a chunk, and warmth by the chunk. -/
def shared (plan : KL.Every.Plan) : R Shared := do
  let turning := if G.chunk ∣ 32 * M.spans then position.tail else position
  let angles (x : Array ℤ) := numbers (turning ++ coordinate) ((range (64 * volume turning)).map fun i => x[i % (64 * G.chunk)]!)
  let all := ((M.settings.layers.zip plan.layers).toList.flatMap fun (L, W) =>
    ((cuts G W L.rotary).1.flatten ++ (cuts G W L.rotary).2).map (·.2)).eraseDups
  pure ⟨⟨← marking position (· = 0), ← marking position (· ≠ 0), ← angles M.settings.cos, ← angles M.settings.sin, ← swapping⟩,
    ← numbers position ((range positions).map fun t => G.warmth[(t + G.offset) / G.chunk]!), stretch, ← firstTiles G,
    ← all.mapM fun y => return (y, ← tiles G y.1 y.2.1 y.2.2)⟩

/-- By heads: the code of o, the hashed tables, and the stages. Pairs of all segments take a stage each, and all but the last
come ahead of the layer's neurons. Further pieces of own segments have stages of their own. In the longest requests all but
the last three tables of tops of pairs have their own root. -/
def attendByHeads (L : Layer) (J : KL.Ten.Join) (C : Shared) (stream : Stream) : R Attended := do
  let some exp := L.soft.cells | throw "exp is a curve in cells"
  let segments := positions / G.keys; let run := if L.rotary then G.chunk / G.keys else segments
  require (L.boost = 1 ∧ W.own.getLast? = segments ∧ W.earlier.getLast? = (pairsIn G run).length ∧
    (G.chunk / G.keys :: W.own).Pairwise (· < ·) ∧ ((G.chunk / G.keys).choose 2 :: W.earlier).Pairwise (· < ·) ∧
    (L.rotary → W.earlier.length = W.own.length)) "the pieces must cover each key once"
  require (W.direct ∧ exp.rule.length ≤ exp.size + exp.pins ∧ L.soft.bits = 0 ∧ L.v.finer = 0 ∧ J.weights ≠ []) "the heads"
  let w ← headWeights name
  let sums ← [("q", queryAxes), ("k", keyAxes), ("v", keyAxes)].mapIdxM fun i (x, axes) => do
    let y := (headSums stream w[i]!).rename [card, home] [piece, card]
    store s!"{name}/{x}/sum" (if i = 0 then y else C.opened y ((w[i + 2]! : Tensor).rename [home] [card])) axes
  let warm := { L with q.shift := L.q.shift + G.bits }; let A := W.soft L.soft
  require (if L.rotary then bounded L A exp C.stretch C.stretch else bounded warm A exp (G.warmth.foldl max 0) 1) "the bound"
  let H ← if L.rotary then project name L (C.rotated sums[0]!) (C.rotated sums[1]!) sums[2]!
    else project name warm (C.warmth * sums[0]!) sums[1]! sums[2]!
  let row ← rowWords name A W.ties
  let top : Tensor ← store s!"{name}/row_top" (row "top" - W.bound) (query :: heads)
  let toRows (x : Tiles) (a : Tensor) := (x.rows * a).summed x.on; let topOf (x : Tiles) := (x.rows * top).summed M.spanAxes
  let (first, marks, total, mix) ← scoresUnder s!"{name}/first" W exp C.opening H (topOf C.opening) (· "top")
  let joined (y : String × ℕ × ℕ × ℕ) : R (Grid × Grid × Totals) := do
    let x := (C.tiles.lookup y.2).get!
    let (scores, tops, a, b, c) ← joinedPiece G s!"{name}/{y.1}" W exp x H J (topOf x)
    pure (scores, tops, toRows x a, toRows x b, toRows x c)
  let own ← (cuts G W L.rotary).1.mapM (·.mapM joined); let pairs ← (cuts G W L.rotary).2.mapM joined
  let later := (own.flatten ++ pairs).map (·.2.2); let most : Tensor := J.weights.head!
  let totals := (added (toRows C.opening marks :: later.map (·.1)), added (most * toRows C.opening total :: later.map (·.2.1)),
    added (most * toRows C.opening mix :: later.map (·.2.2)))
  -- Rows that see one segment have m in larger steps.
  let coarser ← numbers position ((range positions).map fun t =>
    if t < G.chunk ∨ t % (run * G.keys) < G.keys then 2 ^ J.finer else 1)
  let more := J.finer + J.live; let L := { L with scale := L.scale.map (· * 2 ^ more), soft.shift := L.soft.shift + more }
  hashLast [row]
  let (code, rest, _) ← average name L row totals coarser
  let ahead := pairs.length - 1
  let after (k : ℕ) (tables : List Grid) : List Closing := replicate k {} ++ [{ tables }]
  let closings := after 0 [rest] :: after (ahead + 1) (own.head!.map (·.1) ++ [first]) ::
    after (ahead + 2) (own.flatten.map (·.2.1)) :: pairs.mapIdx (fun k y => after (k + 1) [y.1] ++ after 0 [y.2.1]) ++
    [after (ahead + 2) H.tables ++ [{ weights := w }]]
  pure ⟨lowered code, [row, code], closings.foldl beside [], ahead, own.tail.map ({ tables := ·.map (·.1) }),
    if positions = 2 ^ 18 then (pairs.map (·.2.1)).take (pairs.length - 3) else []⟩
/-- o comes back to the cards of its tokens. -/
def attention (plan : KL.Every.Plan) (C : Shared) (i : ℕ) (name : String) (L : Layer) (stream : Stream) : R Attended := do
  let A ← attendByHeads (M := byHeads) G name plan.layers[i]! L G.joins[i]! C stream
  let o : Tensor ← store s!"{name}/o/back" (A.o.rename [card, piece] [home, card]) queryAxes
  pure { A with o := (o + 128).named s!"{name}/o/raised" }
end Readable.Model.Long
