-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Architecture.lean: the abstract syntax of architectures, an inner form of the proofs; no text is written in it. A field's default is its value where a term omits it.
The words `weight` and `table` mean that the term does not fix a constant or a function: it is one of the model's numbers.
-/
import Language.Term

set_option autoImplicit false

namespace StatementLanguage

/-- A real constant: written in the text, or one of the model's numbers. -/
inductive Constant | value (number : Decimal) | weight
  deriving DecidableEq, Repr, Inhabited

/-- A factor: 1, a written number, the square root of a size or its inverse, one weight, a weight for each entry, or 1 plus that;
sigmoid s or sqrt (1 - (sigmoid s)²) for each entry, where the weights s are common to all factors of a block or part. -/
inductive Factor | one | value (number : Decimal) | root (size : Nat) | inverseRoot (size : Nat) | scalar | vector | onePlusVector
  | sigmoid | sigmoidComplement
  deriving DecidableEq, Repr, Inhabited

/-- A bias: none, or a weight for each entry. -/
inductive Bias | none | vector
  deriving DecidableEq, Repr, Inhabited

/-- What a normalization takes its squares from: the row itself; for heads, all heads together; or a second linear map: of the row;
behind parts, a second output map; for heads, a map of the part's input, with a weight for each pair of heads. -/
inductive NormSource | own | allHeads | map
  deriving DecidableEq, Repr, Inhabited

/-- gain · (x - mean) / sqrt (squares / count + epsilon) + bias. -/
structure NormRule where
  /-- Whether the mean is subtracted first (layer normalization). -/
  centred : Bool := false
  epsilon : Constant
  gain : Factor := .vector
  bias : Bias := .none
  /-- The number that divides the squares; none: the number of entries. -/
  count : Option Nat := none
  source : NormSource := .own
  /-- Whether the squares are at least a weight. -/
  floor : Bool := false
  /-- The result y is multiplied by sigmoid (U silu (V y)), where V has this many rows. -/
  gateRank : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

abbrev Norm : Type := Option NormRule

/-- A normalization of heads: one rule for all heads, before or after the rotation. -/
structure HeadNorm where
  rule : NormRule
  /-- Whether it follows clamp and rotation; otherwise it precedes them. -/
  afterRotation : Bool := false
  /-- Whether gains and biases differ by head; at `map` they always do, and at `allHeads` those with a weight for each entry. -/
  byHead : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The group that head h reads: h / (heads / groups); h / ratio, if there is such a group; or as listed (none: the head is idle). -/
inductive Grouping | even | ratio (headsPerGroup : Nat) | listed (groups : List (Option Nat))
  deriving DecidableEq, Repr, Inhabited

/-- The pairs that are rotated: entries 2p and 2p + 1, or entries p and p + `period` / 2. -/
inductive Pairing | neighbours | halves
  deriving DecidableEq, Repr, Inhabited

inductive RotaryScaling
  | none
  /-- All frequencies are divided by `factor`. -/
  | linear (factor : Decimal)
  /-- Pairs that turn at most `lowFrequency` times within `originalContext` positions are slowed by `factor`, those that turn at least
  `highFrequency` times are kept, and those between are interpolated by the number of turns. -/
  | llama3 (factor lowFrequency highFrequency : Decimal) (originalContext : Nat)
  /-- Pairs that turn fewer than `slow` times within the original context are slowed by `factor`, those that turn more than `fast` times
  are kept, and those between are interpolated by the number of the pair; the rotated entries are multiplied by `attentionFactor`.
  `truncate`: Whether the two ends of the interpolation are rounded outwards to whole pairs. -/
  | yarn (factor fast slow attentionFactor : Decimal) (originalContext : Nat) (truncate : Bool)
  /-- The frequency of each pair is divided by a weight; the rotated entries are multiplied by `attentionFactor`. -/
  | byPair (attentionFactor : Decimal)
  deriving DecidableEq, Repr, Inhabited

/-- The column of a table that position i reads: i, or i mod n. -/
inductive Column | position | modulo (n : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Position
  | none
  /-- Pair p < `turned` / 2 has the entries `start` + (2p, 2p + 1) or, in halves, `start` + (p, p + `period` / 2); it turns by
  position · base^(-2p / `period`). `scaling`: Changes the frequencies base^(-2p / `period`). -/
  | rotary (base : Decimal) (start turned period : Nat) (pairing : Pairing) (scaling : RotaryScaling)
  /-- Each pair of neighbours is multiplied by a complex number from a table: one table for the model, or tables for each layer,
  for queries and keys apart, in `sets` sets (head h reads set h mod sets). `sets`: Read only with `perLayer`. -/
  | table (perLayer : Bool) (sets : Nat) (column : Column)
  /-- A slope for each head times the distance of the positions is subtracted from the score. -/
  | linearBias
  deriving DecidableEq, Repr, Inhabited

/-- The factor 1 + slope · ln (1 + ⌊(i + offset) / step⌋) on the query at position i. -/
structure QueryFactor where
  slope : Constant
  (step offset : Nat)
  /-- Whether each head has a weight in place of 1 and, if the slope is a weight, its own slope. -/
  byHead : Bool := false
  /-- Whether the factor is (1 + (i + offset) / step)^slope instead. -/
  power : Bool := false
  /-- Whether the factor is a weight for each value of ⌊(i + offset) / step⌋ instead. The fields `slope`, `byHead` and `power` are then not read. -/
  byStep : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The positions that position i sees: all up to i, the last `length` of them, those from the start of its chunk, or (`by_distance`)
all up to i, each with a loss among the numbers that may hide it. The loss goes by the distance of the runs of 32 that hold the two positions, and
by that of their places within these. -/
inductive Span | all | window (length : Nat) | chunk (length : Nat) | byDistance
  deriving DecidableEq, Repr, Inhabited

/-- Which positions see position 0: those that the span gives, or all. -/
inductive FirstSeen | bySpan | always
  deriving DecidableEq, Repr, Inhabited

/-- The positions j ≤ i that position i may attend to. -/
structure Mask where
  span : Span := .all
  /-- The rule for position 0. -/
  first : FirstSeen := .bySpan
  deriving DecidableEq, Repr, Inhabited

/-- A linear map to a narrow row, and its normalization. -/
structure Latent where
  /-- The number of entries of the narrow row. -/
  rank : Nat
  norm : Norm
  /-- Whether the row before its normalization follows it: 2 · rank entries. -/
  withPlain : Bool := false
  deriving DecidableEq, Repr, Inhabited

inductive KeysAndValues
  /-- Keys and values are two maps of the input. -/
  | direct
  /-- The projection of the keys also gives the values. -/
  | valuesFromKeys
  /-- From a narrow row; the last `shared` entries of each key come from one projection of the input, shared by all heads. -/
  | latent (row : Latent) (shared : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Sparse attention: a position attends to the `top` positions with the largest index scores among those that the mask admits. The
score of position j is the sum over the heads of weight · max (query · key j, 0); the weights are a map of the input. -/
structure Indexer where
  /-- `heads`: The number of queries; all read one key. `size`: The entries of a query and of the key. -/
  (heads size top : Nat)
  /-- Whether the queries of the indexer are maps of the narrow row of the queries. -/
  fromQueryLatent : Bool := false
  /-- `inputNorm`: Of the row from which the indexer's queries are made, unless they come from the narrow row. `keyNorm`: Of the
  indexer's key alone. -/
  (inputNorm keyNorm : Norm := none)
  /-- The rotation of the indexer's queries and key. -/
  position : Position := .none
  /-- On the indexer's queries. -/
  queryFactor : Option QueryFactor := none
  deriving DecidableEq, Repr, Inhabited

/-- `asInLayer`: by the indexer of the first attention of an earlier layer, at the rows of that attention and under the own mask;
`asBefore`: likewise, by the last such indexer in an earlier block. -/
inductive Selection | none | indexer (rule : Indexer) | asInLayer (layer : Nat) | asBefore
  deriving DecidableEq, Repr, Inhabited

inductive Curve
  | identity | relu | reluSquared | silu
  /-- x · sigmoid (`slope` · x). -/
  | swish (slope : Decimal) | geluTanh | geluErf | sigmoid | softplus | exponential
  /-- a x² + c x for x > 0, otherwise b (exp (min (x, d)) - 1 - x) + c x, with weights a, b, c, d. -/
  | xielu
  /-- The public table that the number format has for this place. -/
  | ofFormat
  /-- A function that is one of the model's numbers. -/
  | table
  deriving DecidableEq, Repr, Inhabited

/-- The output is multiplied by this curve at a linear map of the input, for each entry or for each head. -/
structure Gate where
  curve : Curve
  perHead : Bool := false
  /-- In attention: whether the gate reads the narrow row of the queries. -/
  fromQueryLatent : Bool := false
  /-- Of the linear map. -/
  bias : Bias := .none
  deriving DecidableEq, Repr, Inhabited

structure Attention where
  /-- `heads`: Of queries. `keyHeads`: Of keys and values. `size`: The entries of a query and of a key. -/
  (heads keyHeads size : Nat)
  /-- The size of a value; none: `size`. -/
  valueSize : Option Nat := none
  /-- The head of keys and values that a head reads. -/
  grouping : Grouping := .even
  /-- Queries are maps of a narrow row; none: of the input. -/
  query : Option Latent := none
  keys : KeysAndValues := .direct
  /-- The earlier layer whose keys and values are read, if any; with latent keys, its narrow row and shared entries alone. -/
  keysOfLayer : Option Nat := none
  /-- Of the linear map. `queryBias`: Of the map of the input, to the narrow row if there is one. `keyBias`: Of the map of the
  input; with latent keys, of the maps to the narrow row and to the shared entries. `valueBias`: Of the map that gives the values;
  not read at `valuesFromKeys`. -/
  (queryBias keyBias valueBias outputBias : Bias := .none)
  (queryNorm keyNorm valueNorm : Option HeadNorm := none)
  /-- Queries, keys and values are held within ± `clamp`. -/
  clamp : Option Decimal := none
  /-- Turns queries and keys, or lowers the scores. -/
  position : Position
  /-- The last step on the queries. -/
  queryFactor : Option QueryFactor := none
  /-- The factor of the scores; none: 1 / sqrt `size`; `vector`: one for each head. -/
  scale : Option Factor := none
  /-- A score s is replaced by cap · tanh (s / cap). -/
  cap : Option Decimal := none
  mask : Mask := {}
  /-- Which of the positions that the mask admits are attended to; none: all. -/
  selection : Selection := .none
  /-- Whether each head has a weight as a further score, with value 0. -/
  sink : Bool := false
  /-- Whether key and value of position 0 are weights. -/
  firstIsWeight : Bool := false
  /-- On the outputs of the heads, before the output map. -/
  gate : Option Gate := none
  /-- The normalization of the outputs of the heads, before the gate. -/
  outputNorm : Option HeadNorm := none
  /-- The curve of a key's weight, from its score. -/
  scoreCurve : Curve := .exponential
  /-- Whether a score is a mix, by numbers, of the head's own inner product and its neighbour's. -/
  mixedScores : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A state-space layer in the form of Mamba-2: y i is the sum over j ≤ i of decay · step j · (query i · key j) · value j, plus
skip · value i; skip and the rate of decay are weights. Gate, normalization and output map follow. -/
structure StateSpace where
  /-- `size`: The values of a head. `groups`: Of keys and queries; head h reads group h / (`heads` / `groups`). `state`: The entries
  of a key and of a query. `taps`: Of the short convolution; 0: none. -/
  (heads size groups state taps : Nat)
  /-- The number of groups of the normalization; none: `groups`. -/
  normGroups : Option Nat := none
  /-- `curve`: On the rows behind the taps. `gateCurve`: y is multiplied by this curve at a linear map of the input. -/
  (curve gateCurve : Curve := .silu)
  /-- A step is this curve at a linear map with a bias. -/
  stepCurve : Curve := .softplus
  /-- The decay is this curve at -rate · (step (j + 1) + … + step i), and 1 at j = i. -/
  decayCurve : Curve := .exponential
  /-- Of y, with the squares of all heads of a group. -/
  norm : Norm
  normBeforeGate : Bool := false
  /-- The bias of the short convolution. -/
  (tapBias : Bias := .vector)
  /-- The bias of the output map and of the maps of the input, but that of the steps. -/
  bias : Bias := .none
  /-- Bounds on the steps. -/
  (leastStep largestStep : Option Decimal := none)
  /-- Queries, keys and a narrow row that gives the steps are maps of the values behind the taps, each with this normalization; the
  rate of decay differs by entry of the state. -/
  selective : Option Latent := none
  deriving DecidableEq, Repr, Inhabited

/-- The decay of the state: none, fixed for each head, or computed from the input for each head or each entry of the key:
exp (-rate) or exp (-rate · softplus (a linear map with a bias)), with a weight as the rate of each head. -/
inductive Decay | none | fixed | scalar | vector
  deriving DecidableEq, Repr, Inhabited

/-- Linear attention, with or without decay and the delta rule: at each position the state of a head decays and gains the product of key
and value; the output is the state at the query, divided by sqrt `size`. -/
structure LinearAttention where
  /-- `heads`: Of values; head h reads queries and keys of head h / (`heads` / `keyHeads`). `keyHeads`: Of queries and keys.
  `size`: The entries of a query and of a key. `taps`: Of the short convolution of queries, keys and values; 0: none. -/
  (heads keyHeads size valueSize taps : Nat)
  decay : Decay
  /-- Whether a value is written less what the state gives at its key, times a strength, the sigmoid of a linear map of the input. -/
  delta : Bool
  /-- Whether the strength is doubled. -/
  negativeEigenvalues : Bool := false
  /-- On queries, keys and values, behind the taps. -/
  curve : Curve := .silu
  /-- Of each head, behind the curve. `norm`: Of the output of each head, before the gate. -/
  (queryNorm keyNorm norm : Norm := none)
  /-- On the outputs of the heads, before the output map. -/
  gate : Option Gate := none
  deriving DecidableEq, Repr, Inhabited

/-- Neurons: curve (min (gate, limit)) · (clamp (up, limit) + offset), or curve (up) without a gate. Gate and up are linear maps of
the input; a last map gives the output. -/
structure Neurons where
  count : Nat
  curve : Curve
  gated : Bool := true
  /-- `inputBias`: Of gate and up. `outputBias`: Of the last map. -/
  (inputBias outputBias : Bias := .none)
  /-- The gate is at most `limit`, and up within ± `limit`. -/
  limit : Option Decimal := none
  offset : Option Decimal := none
  /-- The normalization of the values, before the last map. -/
  norm : Norm := none
  deriving DecidableEq, Repr, Inhabited

/-- The divisor of the weights: 1, or the sum of the scores of the chosen experts, of all experts, or of those near the
chosen one. -/
inductive Divisor
  | one | chosen | all
  /-- An expert a that was not chosen before e is near e if logit e - logit a is at most `margin` · max (|logit a|, logit e). -/
  | near (margin : Decimal)
  deriving DecidableEq, Repr, Inhabited

/-- Chooses `top` of `experts` experts. The weight of a chosen expert is its score over the divisor. -/
structure Router where
  (experts top : Nat)
  /-- The router's own normalization of the stream; none: it reads the input of the part. -/
  norm : Norm := none
  /-- Of the map that gives the logits. -/
  bias : Bias := .none
  /-- A logit x is replaced by cap · tanh (x / cap). -/
  cap : Option Decimal := none
  /-- The score is this curve at the logit or, if `fromBest` is set, at the logit less the largest logit. -/
  curve : Curve
  fromBest : Bool := false
  /-- Whether experts are chosen by their scores plus a bias; otherwise by their logits. -/
  selectionBias : Bool := false
  /-- The number of groups of experts, and of groups from which experts are chosen. A group counts by the scores of its two best experts,
  or by the numbers by which they are chosen if `selectionBias` is set. -/
  groups : Option (Nat × Nat) := none
  divisor : Divisor
  /-- Multiplies the output of a chosen expert, behind `outputNorm`; `vector`: one for each expert. -/
  outputGain : Factor := .one
  /-- Whether the bias of the selection is added to the logit; otherwise to the score. -/
  biasOnLogit : Bool := false
  /-- A number added to the divisor `chosen`. -/
  epsilon : Option Decimal := none
  deriving DecidableEq, Repr, Inhabited

structure Experts where
  router : Router
  expert : Neurons
  /-- Whether the weight multiplies the input of an expert; otherwise its output. -/
  weightOnInput : Bool := false
  /-- Of each expert's output, with gains of its own, before a weight on the output. -/
  outputNorm : Norm := none
  /-- The width of the narrow rows on which the experts work; none: they work on the input of the part. -/
  latent : Option Nat := none
  /-- The normalization of the row that the experts read. -/
  inputNorm : Norm := none
  deriving DecidableEq, Repr, Inhabited

/-- Neurons in tiles, each with weights of its own and with those at an address in a pool, which the numbers give from the ranked
experts. -/
structure PooledTiles where
  tiles : Nat
  tile : Neurons
  /-- The normalization of the output of the tiles' own weights. -/
  norm : NormRule
  /-- `experts`: The number of experts. `ranks`: The number of ranked experts at a position. `pool`: The number of addresses. -/
  (experts ranks pool : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Operation
  | attention (rule : Attention)
  | stateSpace (rule : StateSpace)
  | linearAttention (rule : LinearAttention)
  /-- A gated short convolution: a · convolution (b · c) for three maps a, b, c of the input, then an output map. `bias`: Of the four
  maps and of the convolution. -/
  | convolution (taps : Nat) (bias : Bias)
  | dense (rule : Neurons)
  /-- Neurons curve (gate) · e, where e is an embedding of the token that belongs to this part. `size`: The number of neurons. -/
  | layerEmbedding (size : Nat) (curve : Curve)
  | experts (rule : Experts)
  | pooledTiles (rule : PooledTiles)
  deriving DecidableEq, Repr, Inhabited

structure Part where
  /-- The part's own normalization of the stream; none: it reads that of the block. -/
  before : Norm := none
  operation : Operation
  /-- The normalization of the result of the operation. -/
  after : Norm := none
  /-- On the result, behind `after`. -/
  gate : Option Gate := none
  /-- `inputGain`: Multiplies the normalized row that the part reads. `outputGain`: Multiplies the result, behind `after` and `gate`. -/
  (inputGain outputGain : Factor := .one)
  deriving DecidableEq, Repr, Inhabited

/-- x ↦ `resultGain` · (`streamGain` · x + `branchGain` · after (sum of the parts at before x)). -/
structure Block where
  before : Norm
  parts : List Part
  after : Norm := none
  (streamGain branchGain resultGain : Factor := .one)
  /-- Whether a second map of the heads' outputs, times a number, is added behind the next block. -/
  mapAgain : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev Layer : Type := List Block

/-- The tokens that count as answers: all, those below a number, or those that the model's numbers mark. -/
inductive Answerable | all | below (count : Nat) | marked
  deriving DecidableEq, Repr, Inhabited

structure Architecture where
  /-- `vocabulary`: The number of tokens. `width`: The entries of a row of the stream. `context`: The largest number of positions. -/
  (vocabulary width context : Nat)
  answerable : Answerable := .all
  /-- Multiplies the embedding of the token. -/
  embeddingGain : Factor := .one
  /-- Whether a row of weights for each position is added to the embedding. -/
  learnedPositions : Bool := false
  /-- Behind the gain and the row of the position. -/
  embeddingNorm : Norm := none
  /-- A layer is a list of blocks; all are applied in order. -/
  layers : List Layer
  finalNorm : Norm
  /-- Whether the head is the embedding. -/
  tied : Bool := false
  headBias : Bias := .none
  /-- Multiplies the logit with its bias, before the cap; `vector`: one for each token. -/
  logitGain : Factor := .one
  /-- A logit x is replaced by cap · tanh (x / cap). -/
  logitCap : Option Decimal := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Rules on indices, common to all number formats -/

def Grouping.group (grouping : Grouping) (heads groups head : Nat) : Option Nat :=
  match grouping with
  | .even => some (head / (heads / groups))
  | .ratio headsPerGroup => if head / headsPerGroup < groups then some (head / headsPerGroup) else none
  | .listed list => list.getD head none

def Column.at (column : Column) (i : Nat) : Nat :=
  match column with | .position => i | .modulo n => i % n

def Span.sees (span : Span) (i j : Nat) : Bool :=
  match span with | .all | .byDistance => true | .window length => i < j + length | .chunk length => i - i % length ≤ j

/-- Whether position i attends to position j ≤ i. -/
def Mask.sees (mask : Mask) (i j : Nat) : Bool :=
  match mask.first with
  | .bySpan => mask.span.sees i j
  | .always => j == 0 || mask.span.sees i j

/-! ## Words of single formats -/

/-- Whether the operation has none of the words `by_distance`, `score_curve`, `mixed_scores` and `pooled_tiles`. -/
def Operation.isCommon : Operation → Bool
  | .attention rule => rule.mask.span != .byDistance && rule.scoreCurve == .exponential && !rule.mixedScores
  | .pooledTiles _ => false
  | _ => true

/-- **Common architectures**: those without the words above and `map_again`, which have rules in the formats of the prover alone. -/
def Architecture.isCommon (architecture : Architecture) : Bool :=
  architecture.layers.all fun layer => layer.all fun block => !block.mapAgain && block.parts.all (·.operation.isCommon)

end StatementLanguage
