-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the families ints and wide of a class share: norms, attention and neurons, whose fitted numbers are words
(functions/menu/FUNCTION.md; the functions themselves are KL.Sized and KL.Broad). -/
import Protocol.Hiding.Kinds
import Protocol.Layer
import KL.Broad
namespace Readable.Menu
open List Model
open KL.Ints (Norm Code codeFine codeFinest)
open KL.Spec.Reach (more)
/-- Whether the class has requests of up to 8,192 positions. -/
@[nospecialize] class Reach extends KL.Spec.Reach
variable [M : Outline] [Reach]

/-- A family's axes. Names of its tables begin with lead. -/
structure Axles where
  (family lead : String) (query : Axis) (heads experts : Axes)
def Axles.keys (A : Axles) : Axes := A.heads ++ pair :: coordinate
def Axles.queries (A : Axles) : Axes := A.query :: A.keys
def share := axis "share" M.cards
def inGroup : Axes := [axis "n2" 4, axis "n3" 32]
def byte (K : KL.Ints.Code) : Axis := if K.length = 2 then axis "two" 2 else three
def coded (K : KL.Ints.Code) : Axes := byte K :: M.channels
/-- Tables of angles and distances are made for the longest request. -/
def allSpans : Axis := if KL.Spec.Reach.long then axis "all_spans" KL.Spec.Reach.spans else span
/-- The weights of a block and of its experts, on these neurons. Those of further kinds come between. -/
def Axles.declared (A : Axles) (layer : String) (dense routed : Axes) (further : List (View × String × Axes × ℕ)) :
    P (List Shape) := do
  let block ← view layer A.family "block"; let experts ← view layer A.family "experts"
  let D := M.channels; let own := owner :: A.experts; let wide := coded codeFinest
  ([(block, "q", A.queries, wide, 1), (block, "k", A.keys, wide, 1), (block, "v", A.keys, wide, 1),
    (block, "first_k", [], A.keys, 3), (block, "first_v", [], A.keys, 3), (block, "o", D, A.queries, 2),
    (block, "gate", dense, coded codeFine, 1), (block, "up", dense, coded codeFine, 1), (block, "down", D, dense, 2)] ++
    further.map (fun x : _ × _ × Axes × ℕ => (x.1, x.2.1, D, x.2.2)) ++
    [(experts, "router", share :: A.experts, D, 2), (experts, "routed_gate", own ++ routed, coded codeFine, 1),
    (experts, "routed_up", own ++ routed, coded codeFine, 1), (experts, "routed_down", own ++ D, routed, 2)]).mapM
    fun ((m, key, rows, columns, bytes) : View × String × Axes × Axes × ℕ) =>
      m.shape s!"{layer}/{A.family}/{key}" rows columns bytes

/-- A kind of a family in a layer, with the family's public tensors. last marks channels that read as a constant. -/
structure Site extends Axles, Common where
  (first notFirst swap cos sin : Tensor) (last : Option Tensor)
  (layer : String) (m : View)
def Axles.site (A : Axles) (C : Common) (angles : Axes) (last : Option Tensor := none) : P Site := do
  let first : Tensor ← marking position (· = 0)
  let byToken (a : Tensor) := C.layout.once (C.layout.byPosition a)
  pure { A, C with first := ← byToken first, notFirst := ← byToken (-first + 1), swap := ← numbers [pair, other] [0, -1, 1, 0]
                   cos := ← told s!"model/{A.family}/cos" angles, sin := ← told s!"model/{A.family}/sin" angles
                   last, layer := "start", m := ← view "start" A.family "family" }
/-- The first spans of a table for the longest request. -/
def inSlot (a : Tensor) : P Tensor := if allSpans.size = M.spans then pure (a.rename [allSpans] [span]) else
  return ((← mapOf [span] [allSpans] (range M.spans)) * a).summed [allSpans]

/-- Constraints that wait for the layer's end. -/
abbrev Roots := StateT (List Tensor) R

namespace Site
variable (x : Site)
def kind (name : String) (layer := x.layer) : P Site := return { x with layer, m := ← view layer x.family name }
def word (name : String) (on : Axes := []) : P Tensor :=
  wordsOf s!"{x.layer}/{x.family}/{name}" on (if name.endsWith "_eps" ∨ name.endsWith "_target" then 90 else 48)
def weight (key : String) : R Tensor := return ← Readable.weight s!"{x.layer}/{x.family}/{key}"
def store (name : String) (a : Tensor) (on : Axes) : P Atom := stored s!"{x.layer}/{name}" a (x.m.tokens ++ on)
/-- A table with an entry for each token and index of the axes; a hashed one of a few words a token, with 32 tokens in a place. -/
def table (name : String) (on : Axes) (fields : List (String × ℕ)) (hashed := false) : R Grid :=
  let (chunk, slots) := on.dropLast.splitAt (firstSlot on.dropLast (fields.map (·.2)).sum)
  Readable.table s!"{x.layer}/{x.lead}{name}" [] x.m.tokens.tail chunk slots on.getLast! fields hashed 8
def words (name : String) (on : Axes) (fields : List (String × ℕ)) : R Grid :=
  let (chunk, slots) := on.splitAt (firstSlot on (fields.map (·.2)).sum)
  Readable.table s!"{x.layer}/{x.lead}{name}" [] [x.m.slot, span] chunk slots pos fields (hashed := true)
/-- The bytes of a code, from the bits of some inputs that exclude each other. -/
def features (K : KL.Ints.Code) (inputs : List Tensor) : P Tensor := do
  let forms := added (← inputs.flatMapM fun input => K.zipIdx.mapM fun ((one, coefs), k) =>
    return (← mapOf [] [byte K] [k] : Tensor) * (weighed coefs input.bits + one))
  let some last := x.last | pure forms
  pure (forms - last * forms + (← numbers [byte K] ((range K.length).map (K.feature (512 + 1024)))) * last)
def forms (code : Tensor) : R (Tensor × Tensor) := return (2 * (code - middle 14) + 1, ← x.features codeFinest [code.from 3])
def headForm (code : Tensor) (bytes : Axis) : R Tensor := do
  let n := code.from 2 + code.plane 1 - 2049
  pure ((← mapOf [] [bytes] [0]) * x.last.elim n fun last => n - last * (n - 1024))

/-! ## Norms -/
/-- m = ⌊numerator / divisor⌋ -/
def quotient (t : Grid) (numerator divisor : Tensor) : R Unit := do
  rule (t "m" * divisor + t "rest" - numerator); rule (t "rest" + t "room" + 1 - divisor)
/-- As Model.normWords. The divisor may have a floor. Returns the table of m, and the divisor. -/
def normWords (V : Tensor) (N : Norm) (further : List (String × ℕ) := []) : R (Grid × Tensor) := do
  let length ← x.words s!"{N.name}/length" [] ([("root", N.root), ("rest", N.root + 1), ("room", N.root + 1)] ++
    if N.floored then [("short", N.floorBits), ("past", N.root)] else [])
  let scale ← x.words s!"{N.name}/scale" [] ([("m", N.m), ("rest", N.root), ("room", N.root)] ++ further)
  let divisor := length "root" + 1 + length "short"
  if N.floored then
    length.zeroProduct (length "short") (length "past"); rule (divisor - length "past" - (← x.word s!"{N.name}_floor"))
  rule (length "root" * length "root" + length "rest" - (V * V).summed M.channels - (← x.word s!"{N.name}_eps"))
  rule (length "rest" + length "room" - 2 * length "root")
  quotient scale N.target divisor; pure (scale, divisor)
/-- As Model.outerNorm, into the common code. Returns the carry and the table of rests too. -/
def outerNorm (V : Tensor) (N : Norm) (into : Stream) : R (Stream × Atom × Grid) := do
  let cell := 14 - N.top; let code := into.table "code"
  let (scale, divisor) ← x.normWords V N [("fraction", 32), ("carry", 24), ("over", N.spill)]
  scale.zeroProduct (scale "over") (2 ^ 24 - 1 - scale "carry")
  rule ((← x.word "gain") * divisor + 2 ^ 31 - scale "fraction" - 2 ^ 32 * (scale "carry" + scale "over"))
  let t ← x.table "stream/rest" M.channels [("low", N.shift), ("top", N.top), ("excess", N.excess + 1)]
  let beyond := 2 ^ cell * (t "top" + (← clamp t (t "top") false)) - middle 14
  t.rule (scale "m" * V - (t "low" + 2 ^ N.shift * beyond) - (code.slice 0 cell).scaled (2 ^ N.shift))
  rule (t "top" - code.from cell)
  pure ({ into with tables := into.tables ++ [scale], capsLater := into.capsLater + added (scale "over").bits },
    ← x.store "carry" (scale "carry") [], t)
/-- The norm ahead of the neurons has a table for plain layers and one for those with experts. There choose gets the router's
sums and the largest logit, on which a sigmoid of that reach scales the experts' input. Returns the inputs of both halves. -/
def innerNorm {α : Type} (V : Atom) (N : Norm) (reach : ℕ) (choose : Site → Tensor → Tensor → R α) : R (Tensor × Tensor × α) := do
  let (scale, _) ← x.normWords V N; let cell := 14 - N.top
  let inner (y : Site) (name : String) (further : List (String × ℕ)) : R Grid := do
    let t ← y.table name M.channels ([("low", N.shift), ("code", 14), ("excess", N.excess + 1)] ++ further)
    let whole := t "code" + 2 ^ cell * (← clamp t ((t "code").from cell) false) - middle 14
    t.rule (y.m.here (scale "m") * (← y.m.own V) - (t "low" + 2 ^ N.shift * whole)); pure t
  let y ← x.kind "experts"
  let plain ← inner (← x.kind "plain") "inner" []; let t ← inner y "routed/inner" [("routed", 26)]
  let input ← x.store "inner/features" (← x.features codeFine [(plain "code").from 3, (t "code").from 3]) (coded codeFine)
  let fine : Tensor ← y.store "inner/x" (2 * (t "code" - middle 14) + 1) M.channels
  let (best, form) ← curveRules (← y.words "share" [] (curveFields KL.Ints.sigmoid reach reach)) KL.Ints.sigmoid
  let chosen ← choose y ((fine * (← x.weight "router")).summed M.channels) best
  t.rule (form KL.Ints.share * fine + 2049 * 2 ^ 14 - t "routed")
  pure (input, ← y.store "routed/features" (← x.features codeFine [(t "routed").from 15]) (coded codeFine), chosen)

/-! ## Attention -/
/-- q, k and v. The sums of q and k pass through normed, are rotated, scaled and rounded. Queries may have their own rotation. -/
def project (input cos sin : Tensor) (shift : ℕ) (normed : String → Atom → Roots Tensor) (ofQueries := (cos, sin, shift)) :
    Roots (Tensor × Tensor × Tensor) := do
  let sums (key : String) : R Tensor := return (input * (← x.weight key)).summed (coded codeFinest)
  let opened (key : String) : R Tensor := return x.notFirst * (← sums key) + x.first * (← x.weight s!"first_{key}")
  let qSums ← x.store "q/sum" (← sums "q") x.queries; let kSums ← x.store "k/sum" (← opened "k") x.keys
  let queries ← x.table "queries" x.queries [("rest", ofQueries.2.2)]
  let keys ← x.table "keys" x.keys [("rest", shift), ("low", 8), ("code", 15), ("excess", 6)]
  let rounded (name : String) (t : Grid) (sums : Atom) (on : Axes) (turn := (cos, sin, shift)) : Roots Tensor := do
    let (cos, sin, shift) := turn
    let y ← normed name sums
    let turned := x.layout.byPosition cos * y + x.layout.byPosition sin * (x.swap * y.rename [pair] [other]).summed [other]
    let z ← x.store name (((← x.word name (on.erase pair)) * turned + 2 ^ (shift - 1) - t "rest") / (2 ^ shift : ℕ)) on
    let z := { z with reach := if shift ≤ 32 then 92 else 88 }
    t.whole z 15; pure z
  let q ← rounded "q" queries qSums x.queries ofQueries; let k ← rounded "k" keys kSums x.keys
  let value := keys "code" - 2 ^ 14
  keys.rule ((← opened "v") + 2 ^ 7 - (keys "low" + 2 ^ 8 * (value + 2 ^ 9 * (← clamp keys ((keys "code").from 9) false))))
  pure (q, k, ← x.store "v" value x.keys)
/-- What a curve for exp gives: the gap, the factors of the weight, the mark of the top, and the plane that later keys set. -/
structure Power where
  (gap coarse fine top last : Tensor)
def scoreTable (name : String) (fold : Axis) (fields : List (String × ℕ)) : R Grid :=
  Readable.table s!"{x.layer}/{name}" [] [x.m.slot, row, pos] [fold, x.query, x.heads.head!] x.heads.tail key fields (align := 8)
def rowWords (keys finer further : ℕ) : R Grid := x.words "heads" (x.query :: x.heads)
  [("top", 35), ("ties", (keys - 1).size), ("m", 19 + more + finer), ("rest", 34 + more + further), ("room", 34 + more + further)]
/-- As Model.average. The totals may have further bits. -/
def average (sums : Grid) (totals : Totals) (coarser : Tensor := 1) (further := 0) : R Tensor := do
  let (marks, total, mix) := totals; let twice := sums "rest" + sums "room" + 1; let shift := 40 + more + further
  rule (marks - 1 - sums "ties") sums.sized
  rule (2 * coarser * total - twice) sums.sized
  rule ((2 * sums "m" - 1) * twice + 2 * sums "rest" - 2 ^ (2 + further) * (← x.word "o" (x.query :: x.heads)))
  let mix ← x.store "mix" mix x.queries
  let code ← x.table "o" x.queries [("code", 16)] (hashed := true)
  let o : Tensor := (← x.store "o/value" (code "code" - 2 ^ 15 - 128) x.queries) + 128
  let rest ← x.table "o/rest" x.queries [("low", shift)]
  rest.rule (coarser * sums "m" * mix + 2 ^ (shift - 1) - rest "low" - 2 ^ shift * o)
  pure (o.named "o/raised")
def bound : Tensor := 2 ^ 34 - 256
/-- The heads' output. The curve ends at window, and scored turns the products of q and k into scores. -/
def attend (qkv : Tensor × Tensor × Tensor) (fields : List (String × ℕ)) (window : ℕ) (exp : Grid → R Power)
    (scored : Tensor → R Tensor) : R Tensor := do
  let (q, k, v) := qkv; let asKey (a : Tensor) := a.rename position [keySpan, key]; let ceiling := 2 ^ 35 + bound + window + 1
  let sums ← x.rowWords positions 0 0; let t ← x.scoreTable "scores" fold fields; let e ← exp t
  let top := (x.rows * (sums "top" - bound - ceiling)).summed [span]
  let scores ← scored ((x.tiles * q * asKey k).summed (span :: keySpan :: pair :: coordinate))
  t.rule (ceiling + top - x.later * top - scores - e.gap)
  t.rule (e.last - x.later)
  let weights : Tensor ← stored "P" ((← stored "coarse" e.coarse) * (← stored "fine" e.fine))
  x.average sums ((x.rows * e.top).summed [row, fold, key], (x.tiles * weights).summed [row, fold, keySpan, key],
    (x.tiles * weights * asKey v).summed [row, fold, keySpan, key])

/-! ## Neurons -/
/-- On the neurons N, with curves that are words on the axes groups. -/
def activation (half : String) (gate up : Tensor) (N groups : Axes) : R Atom :=
  return (← Model.activation s!"{x.layer}/{half}" x.m.tokens N KL.Ints.stages 27 22
    (fun plane => x.word s!"{half}silu" (groups ++ [three, plane])) (← x.word s!"{half}times" groups) gate up).2
/-- The dense neurons, and those of the chosen experts. -/
def halves (plain routed chosen : Tensor) (dense N groups : Axes) : R Atom × R Atom :=
  let sums (key : String) : R Tensor := return (plain * (← x.weight key)).summed (coded codeFine)
  let picked (key : String) : R Tensor :=
    return (chosen * routed * (← x.weight key)).summed (owner :: x.experts ++ coded codeFine)
  (do x.activation "" (← sums "gate") (← sums "up") dense (dense.take 2), do
    let y ← x.kind "experts"
    y.activation "routed_" (← y.store "routed_gate_sums" (← picked "routed_gate") N) (← picked "routed_up") N groups)
end Site
end Readable.Menu
