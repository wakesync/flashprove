-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of the integer transformer, and the shapes of its committed weights (functions/ints/FUNCTION.md). -/
import Protocol.Hiding.Bounds
import KL.TenBody
namespace Readable
open List
open KL.Ten (Settings Dims Coding Half)

def Model.axis (name : String) (size : ℕ) : Axis := { name, size }
def Model.largestDivisor (n limit : ℕ) : ℕ := Nat.findGreatest (· ∣ n) limit
/-- Axes that multiply to n. All but the first are as large as their limits allow. -/
def Model.splitAxis (name : String) (n : ℕ) (limits : List ℕ) : Axes :=
  let (first, parts) := limits.foldr (fun limit (n, parts) => let d := largestDivisor n limit; (n / d, d :: parts)) (n, [])
  (first :: parts).mapIdx fun i size => axis s!"{name}{i}" size
/-- The model's public settings, the terms of its requests, and a batch's size: a card has slots of 32 x spans positions. -/
@[nospecialize] class Model where
  settings : Settings
  terms : KL.Ends.Terms
  (cards slots spans : ℕ)
  /-- The entries in a row of the model commitment, and the length of its code. -/
  (rowLength symbols : ℕ)
  /-- The bits of a verdict that aren't shown, and whether requests share slots. -/
  (unshown : List ℕ := []) (packed : Bool := false)
  /-- Long requests (Protocol/Long) cut spans and heads otherwise, have wider tables, and turn cards from tokens to heads. -/
  (spanAxes : Axes := [Model.axis "span" spans]) (heads : Axes := Model.splitAxis "head" settings.dims.heads [2, 2])
  (rows : ℕ := 256) (turned : Bool := false)
/-- What the ends and the safeguards need of any function: these sizes, the stream's axes and those of the embedding's lines. -/
@[nospecialize] class Outline where
  terms : KL.Ends.Terms
  (cards slots spans layers : ℕ) (channels embeddingLines : Axes)
  (unshown : List ℕ := []) (spanAxes : Axes := [Model.axis "span" spans])
namespace Model
abbrev Layer := KL.Ten.Block
export Outline (layers channels embeddingLines)
def lane := axis "v_lane" 32
/-- The vocabulary, as the embedding cuts its lines. A place has at most so many entries, which fill up to 352 rows. -/
def cutLines (lines cards most : ℕ) : Axes :=
  let runs := lines / (32 * cards); let n := largestDivisor runs 20; let entries := largestDivisor n most
  [axis "v_part" cards, axis "v_block" (runs / n), axis "v_piece" (n / entries), axis "v_entry" entries, lane]
instance [M : Model] : Outline := let dims := M.settings.dims
  { M with layers := M.settings.layers.size, embeddingLines := cutLines dims.lines M.cards (352 / M.settings.width)
           channels := axis "part" 2 :: splitAxis "d" (dims.width / 2) [2, 2, if dims.width % 5 = 0 then 5 else 3, 32] }
/-- A committed tensor, whose entries have so many bits. -/
structure Shape where
  name : String
  (rows columns : Axes)
  bits : ℕ
deriving Inhabited
/-- A claim on a matrix parts at the shortest run of last axes that fills 16 places of width words. -/
def Shape.line (x : Shape) (width := 512) : ℕ :=
  let lines := x.columns.tails.filter fun l => volume l ≥ 16 * width ∧ width ∣ volume l
  ((lines.find? (volume · = volume (lines.getLastD []))).getD x.columns).length

section
variable [M : Outline]
def cardAxis (name : String) : Axis := { name, size := M.cards, isCard := true }

/-! ## Tokens -/
def card := cardAxis "card"
def slot := axis "slot" M.slots
def span := axis "span" M.spans
def pos := axis "pos" 32
def position : Axes := M.spanAxes ++ [pos]
def positions : ℕ := volume position
def tokens : Axes := card :: slot :: position
/-- The card that holds an expert. share is the same index as a plain axis. -/
def owner := cardAxis "owner"
/-- In a table whose cards have heads, the card that has the token. -/
def piece := axis "piece" M.cards
/-- The embedding's lines, with the card that holds the line. -/
def ownedLines : Axes := cardAxis "v_owner" :: embeddingLines.tail

def probe := axis "probe" 1
def pattern := axis "pattern" M.terms.test.patterns
def state := axis "pattern_state" 64
/-- A line for each layer and the head, and then one for thresholds, counts and the question. -/
def guardLines : Axes := [axis "guard_share" M.cards, axis "guard_line" (roundUp (layers + 2) 8 / M.cards)]
/-- **The safeguard commitment**: the probe's lines, and for each token the steps of the patterns' automata. -/
def guardOracle : List Shape :=
  [⟨"safeguard/words", guardLines ++ [probe], channels, 16⟩,
    ⟨"safeguard/steps", ownedLines.take 2, ownedLines.drop 2 ++ [pattern, state], 8⟩]
end

/-! ## Features, heads, neurons, experts and the head's lines -/
variable [M : Model]
abbrev dims : Dims := M.settings.dims
def three := axis "three" 3
/-- A code turns one or two inputs into two or three bytes, which the matrices read. -/
def features (K : Coding) : Axes := (if K.features = 2 then axis "two" 2 else three) :: channels.drop (K.parts.length - 1)
def allHeads : Axes := if M.turned then card :: heads else heads
def query := axis "query" dims.queries
/-- Coordinates c and c + 64 of a head are a pair. -/
def pair := axis "pair" 2
def coordinate : Axes := splitAxis "c" 64 [32]
def keyAxes : Axes := heads ++ pair :: coordinate
def queryAxes : Axes := query :: keyAxes
/-- Two axes of groups, and two of the 128 neurons in a group. -/
def neurons (L : Layer) (H : Half) : Axes :=
  splitAxis (if L.router.isSome then "neurons" else "dense") (128 * H.groups.size) [4, 4, 32]
def expert : Axes := splitAxis "expert" (dims.experts / M.cards) [4]
def share := axis "share" M.cards
def headLines : Axes :=
  let places := dims.lines / 512; let n := largestDivisor places 256
  [axis "h_group" (places / n), axis "h_block" n, axis "h_piece" 1, axis "h_entry" 16, lane]

/-- No division above drops a rest. -/
def evenlyCut : Bool := volume channels = dims.width ∧ volume embeddingLines = dims.lines ∧ volume headLines = dims.lines ∧
  M.cards ∣ dims.experts

/-! ## Weights -/
def halves (L : Layer) : List (String × Half) := ("", L.plain) :: L.router.toList.map fun R => ("routed_", R.half)
/-- A layer's tensors. Every matrix has its inputs last. -/
def layerTensors (L : Layer) : List (String × Axes × ℕ) :=
  let wide := features M.settings.code
  let half (name : String) (H : Half) (under : Axes) := let N := neurons L H
    [(name ++ "gate", under ++ N ++ features L.code, 8), (name ++ "up", under ++ N ++ features L.code, 8),
      (name ++ "down", under ++ channels ++ N, H.bits)]
  [("q", queryAxes ++ wide, 8), ("k", keyAxes ++ wide, 8), ("v", keyAxes ++ wide, 8), ("first_k", keyAxes, 23),
    ("first_v", keyAxes, 23), ("o", channels ++ queryAxes, L.bits)] ++ half "" L.plain [] ++ L.router.toList.flatMap fun R =>
    ("router", share :: expert ++ channels, R.weightBits) :: half "routed_" R.half (owner :: expert)
/-- The oracle that holds a tensor of layer i: one for two layers' neurons and what closes about then. Any rule serves. -/
def oracleOf (i : ℕ) (key : String) : String :=
  let later := if key ∈ ["q", "k", "v"] then 6 - i % 4 else if key = "o" then 1 else 0
  if key ∈ ["first_k", "first_v"] then "firsts" else s!"tree{min (i + later) (layers - 1) / 2}"
/-- The cards share the rows, which are as short as a multiple of 2 ^ 13 can be. -/
def shaped (name : String) (axes : Axes) (bits : ℕ) : Shape :=
  let cuts := (range' 1 (axes.length - 1)).filter fun k => M.cards ∣ volume (axes.take k)
  let k := (cuts.filter fun k => 2 ^ 13 ∣ volume (axes.drop k)).getLastD cuts.head!
  ⟨name, axes.take k, axes.drop k, bits⟩
/-- **The model commitment**: its oracles, each with its tensors. -/
def modelOracles : List (String × List Shape) :=
  let all := M.settings.layers.toList.zipIdx.flatMap fun (L, i) =>
    (layerTensors L).map fun (key, axes, bits) => (oracleOf i key, shaped s!"layer{i}/{key}" axes bits)
  ("embedding", [⟨"embedding/lines", ownedLines.take 3, ownedLines.drop 3 ++ channels, M.settings.embedding⟩]) ::
  ("head", [⟨"head/lines", headLines.dropLast, lane :: features M.settings.code, 8⟩]) ::
  (all.map (·.1)).eraseDups.map fun name => (name, (all.filter (·.1 = name)).map (·.2))
end Model
end Readable
