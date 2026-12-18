-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Decode.lean: the program of a term in normal form.
-/
import Language.Grammar

set_option autoImplicit false

namespace StatementLanguage

namespace Term

def toNumber : Term → Except String Nat
  | .number n => pure n
  | _ => throw "a number is expected"
def toInteger : Term → Except String Int
  | .number n => pure n
  | .decimal value => pure (-value.wholePart)
  | _ => throw "an integer is expected"
def toDecimal : Term → Except String Decimal
  | .decimal value => pure value
  | _ => throw "a decimal is expected"
def toText : Term → Except String String
  | .text value => pure value
  | _ => throw "a text is expected"
def toFlag : Term → Except String Bool
  | .node "true" [] => pure true
  | .node "false" [] => pure false
  | _ => throw "true or false is expected"
def toOptional {α : Type} (ofTerm : Term → Except String α) (term : Term) : Except String (Option α) :=
  if term = .node "none" [] then pure none else some <$> ofTerm term
def toOrWeight (term : Term) : Except String (Option Int) :=
  if term = .node "weight" [] then pure none else some <$> toInteger term
def toList {α : Type} (ofTerm : Term → Except String α) : Term → Except String (List α)
  | .list items => items.mapM ofTerm
  | _ => throw "a list is expected"
def toPair {α β : Type} (first : Term → Except String α) (second : Term → Except String β) : Term → Except String (α × β)
  | .list [x, y] => return (← first x, ← second y)
  | _ => throw "a pair is expected"

end Term

def Constant.ofTerm : Term → Except String Constant
  | .decimal number => pure (.value number)
  | .node "weight" [] => pure .weight
  | _ => throw "a value of constant is expected"

def Factor.ofTerm : Term → Except String Factor
  | .node "one" [] => pure .one
  | .decimal number => pure (.value number)
  | .node "root" [(_, size)] =>
    return .root (← Term.toNumber size)
  | .node "inverse_root" [(_, size)] =>
    return .inverseRoot (← Term.toNumber size)
  | .node "scalar" [] => pure .scalar
  | .node "vector" [] => pure .vector
  | .node "one_plus_vector" [] => pure .onePlusVector
  | .node "sigmoid" [] => pure .sigmoid
  | .node "sigmoid_complement" [] => pure .sigmoidComplement
  | _ => throw "a value of factor is expected"

def Bias.ofTerm : Term → Except String Bias
  | .node "none" [] => pure .none
  | .node "vector" [] => pure .vector
  | _ => throw "a value of bias is expected"

def NormSource.ofTerm : Term → Except String NormSource
  | .node "own" [] => pure .own
  | .node "all_heads" [] => pure .allHeads
  | .node "map" [] => pure .map
  | _ => throw "a value of norm_source is expected"

def NormRule.ofTerm : Term → Except String NormRule
  | .node "norm" [(_, centred), (_, epsilon), (_, gain), (_, bias), (_, count), (_, source), (_, floor), (_, gateRank)] =>
    return ⟨← Term.toFlag centred, ← Constant.ofTerm epsilon, ← Factor.ofTerm gain, ← Bias.ofTerm bias,
      ← Term.toOptional Term.toNumber count, ← NormSource.ofTerm source, ← Term.toFlag floor,
      ← Term.toOptional Term.toNumber gateRank⟩
  | _ => throw "a value of norm_rule is expected"

def HeadNorm.ofTerm : Term → Except String HeadNorm
  | .node "head_norm" [(_, rule), (_, afterRotation), (_, byHead)] =>
    return ⟨← NormRule.ofTerm rule, ← Term.toFlag afterRotation, ← Term.toFlag byHead⟩
  | _ => throw "a value of head_norm is expected"

def Grouping.ofTerm : Term → Except String Grouping
  | .node "even" [] => pure .even
  | .node "ratio" [(_, headsPerGroup)] =>
    return .ratio (← Term.toNumber headsPerGroup)
  | .node "listed" [(_, groups)] =>
    return .listed (← Term.toList (Term.toOptional Term.toNumber) groups)
  | _ => throw "a value of grouping is expected"

def Pairing.ofTerm : Term → Except String Pairing
  | .node "neighbours" [] => pure .neighbours
  | .node "halves" [] => pure .halves
  | _ => throw "a value of pairing is expected"

def RotaryScaling.ofTerm : Term → Except String RotaryScaling
  | .node "none" [] => pure .none
  | .node "linear" [(_, factor)] =>
    return .linear (← Term.toDecimal factor)
  | .node "llama3" [(_, factor), (_, lowFrequency), (_, highFrequency), (_, originalContext)] =>
    return .llama3 (← Term.toDecimal factor) (← Term.toDecimal lowFrequency) (← Term.toDecimal highFrequency)
      (← Term.toNumber originalContext)
  | .node "yarn" [(_, factor), (_, fast), (_, slow), (_, attentionFactor), (_, originalContext), (_, truncate)] =>
    return .yarn (← Term.toDecimal factor) (← Term.toDecimal fast) (← Term.toDecimal slow) (← Term.toDecimal attentionFactor)
      (← Term.toNumber originalContext) (← Term.toFlag truncate)
  | .node "by_pair" [(_, attentionFactor)] =>
    return .byPair (← Term.toDecimal attentionFactor)
  | _ => throw "a value of rotary_scaling is expected"

def Column.ofTerm : Term → Except String Column
  | .node "position" [] => pure .position
  | .node "modulo" [(_, n)] =>
    return .modulo (← Term.toNumber n)
  | _ => throw "a value of column is expected"

def Position.ofTerm : Term → Except String Position
  | .node "none" [] => pure .none
  | .node "rotary" [(_, base), (_, start), (_, turned), (_, period), (_, pairing), (_, scaling)] =>
    return .rotary (← Term.toDecimal base) (← Term.toNumber start) (← Term.toNumber turned) (← Term.toNumber period)
      (← Pairing.ofTerm pairing) (← RotaryScaling.ofTerm scaling)
  | .node "table" [(_, perLayer), (_, sets), (_, column)] =>
    return .table (← Term.toFlag perLayer) (← Term.toNumber sets) (← Column.ofTerm column)
  | .node "linear_bias" [] => pure .linearBias
  | _ => throw "a value of position is expected"

def QueryFactor.ofTerm : Term → Except String QueryFactor
  | .node "query_factor" [(_, slope), (_, step), (_, offset), (_, byHead), (_, power), (_, byStep)] =>
    return ⟨← Constant.ofTerm slope, ← Term.toNumber step, ← Term.toNumber offset, ← Term.toFlag byHead, ← Term.toFlag power,
      ← Term.toFlag byStep⟩
  | _ => throw "a value of query_factor is expected"

def Span.ofTerm : Term → Except String Span
  | .node "all" [] => pure .all
  | .node "window" [(_, length)] =>
    return .window (← Term.toNumber length)
  | .node "chunk" [(_, length)] =>
    return .chunk (← Term.toNumber length)
  | .node "by_distance" [] => pure .byDistance
  | _ => throw "a value of span is expected"

def FirstSeen.ofTerm : Term → Except String FirstSeen
  | .node "by_span" [] => pure .bySpan
  | .node "always" [] => pure .always
  | _ => throw "a value of first_seen is expected"

def Mask.ofTerm : Term → Except String Mask
  | .node "mask" [(_, span), (_, first)] =>
    return ⟨← Span.ofTerm span, ← FirstSeen.ofTerm first⟩
  | _ => throw "a value of mask is expected"

def Latent.ofTerm : Term → Except String Latent
  | .node "latent" [(_, rank), (_, norm), (_, withPlain)] =>
    return ⟨← Term.toNumber rank, ← Term.toOptional NormRule.ofTerm norm, ← Term.toFlag withPlain⟩
  | _ => throw "a value of latent is expected"

def KeysAndValues.ofTerm : Term → Except String KeysAndValues
  | .node "direct" [] => pure .direct
  | .node "values_from_keys" [] => pure .valuesFromKeys
  | .node "latent_keys" [(_, row), (_, shared)] =>
    return .latent (← Latent.ofTerm row) (← Term.toNumber shared)
  | _ => throw "a value of keys_and_values is expected"

def Indexer.ofTerm : Term → Except String Indexer
  | .node "indexer" [(_, heads), (_, size), (_, top), (_, fromQueryLatent), (_, inputNorm), (_, keyNorm), (_, position),
      (_, queryFactor)] =>
    return ⟨← Term.toNumber heads, ← Term.toNumber size, ← Term.toNumber top, ← Term.toFlag fromQueryLatent,
      ← Term.toOptional NormRule.ofTerm inputNorm, ← Term.toOptional NormRule.ofTerm keyNorm, ← Position.ofTerm position,
      ← Term.toOptional QueryFactor.ofTerm queryFactor⟩
  | _ => throw "a value of indexer is expected"

def Selection.ofTerm : Term → Except String Selection
  | .node "none" [] => pure .none
  | .node "indexer" fields => return .indexer (← Indexer.ofTerm (.node "indexer" fields))
  | .node "as_in_layer" [(_, layer)] =>
    return .asInLayer (← Term.toNumber layer)
  | .node "as_before" [] => pure .asBefore
  | _ => throw "a value of selection is expected"

def Curve.ofTerm : Term → Except String Curve
  | .node "identity" [] => pure .identity
  | .node "relu" [] => pure .relu
  | .node "relu_squared" [] => pure .reluSquared
  | .node "silu" [] => pure .silu
  | .node "swish" [(_, slope)] =>
    return .swish (← Term.toDecimal slope)
  | .node "gelu_tanh" [] => pure .geluTanh
  | .node "gelu_erf" [] => pure .geluErf
  | .node "sigmoid" [] => pure .sigmoid
  | .node "softplus" [] => pure .softplus
  | .node "exponential" [] => pure .exponential
  | .node "xielu" [] => pure .xielu
  | .node "of_format" [] => pure .ofFormat
  | .node "table" [] => pure .table
  | _ => throw "a value of curve is expected"

def Gate.ofTerm : Term → Except String Gate
  | .node "gate" [(_, curve), (_, perHead), (_, fromQueryLatent), (_, bias)] =>
    return ⟨← Curve.ofTerm curve, ← Term.toFlag perHead, ← Term.toFlag fromQueryLatent, ← Bias.ofTerm bias⟩
  | _ => throw "a value of gate is expected"

def Attention.ofTerm : Term → Except String Attention
  | .node "attention" [(_, heads), (_, keyHeads), (_, size), (_, valueSize), (_, grouping), (_, query), (_, keys),
      (_, keysOfLayer), (_, queryBias), (_, keyBias), (_, valueBias), (_, outputBias), (_, queryNorm), (_, keyNorm),
      (_, valueNorm), (_, clamp), (_, position), (_, queryFactor), (_, scale), (_, cap), (_, mask), (_, selection), (_, sink),
      (_, firstIsWeight), (_, gate), (_, outputNorm), (_, scoreCurve), (_, mixedScores)] =>
    return ⟨← Term.toNumber heads, ← Term.toNumber keyHeads, ← Term.toNumber size, ← Term.toOptional Term.toNumber valueSize,
      ← Grouping.ofTerm grouping, ← Term.toOptional Latent.ofTerm query, ← KeysAndValues.ofTerm keys,
      ← Term.toOptional Term.toNumber keysOfLayer, ← Bias.ofTerm queryBias, ← Bias.ofTerm keyBias, ← Bias.ofTerm valueBias,
      ← Bias.ofTerm outputBias, ← Term.toOptional HeadNorm.ofTerm queryNorm, ← Term.toOptional HeadNorm.ofTerm keyNorm,
      ← Term.toOptional HeadNorm.ofTerm valueNorm, ← Term.toOptional Term.toDecimal clamp, ← Position.ofTerm position,
      ← Term.toOptional QueryFactor.ofTerm queryFactor, ← Term.toOptional Factor.ofTerm scale,
      ← Term.toOptional Term.toDecimal cap, ← Mask.ofTerm mask, ← Selection.ofTerm selection, ← Term.toFlag sink,
      ← Term.toFlag firstIsWeight, ← Term.toOptional Gate.ofTerm gate, ← Term.toOptional HeadNorm.ofTerm outputNorm,
      ← Curve.ofTerm scoreCurve, ← Term.toFlag mixedScores⟩
  | _ => throw "a value of attention is expected"

def StateSpace.ofTerm : Term → Except String StateSpace
  | .node "state_space" [(_, heads), (_, size), (_, groups), (_, state), (_, taps), (_, normGroups), (_, curve), (_, gateCurve),
      (_, stepCurve), (_, decayCurve), (_, norm), (_, normBeforeGate), (_, tapBias), (_, bias), (_, leastStep), (_, largestStep),
      (_, selective)] =>
    return ⟨← Term.toNumber heads, ← Term.toNumber size, ← Term.toNumber groups, ← Term.toNumber state, ← Term.toNumber taps,
      ← Term.toOptional Term.toNumber normGroups, ← Curve.ofTerm curve, ← Curve.ofTerm gateCurve, ← Curve.ofTerm stepCurve,
      ← Curve.ofTerm decayCurve, ← Term.toOptional NormRule.ofTerm norm, ← Term.toFlag normBeforeGate, ← Bias.ofTerm tapBias,
      ← Bias.ofTerm bias, ← Term.toOptional Term.toDecimal leastStep, ← Term.toOptional Term.toDecimal largestStep,
      ← Term.toOptional Latent.ofTerm selective⟩
  | _ => throw "a value of state_space is expected"

def Decay.ofTerm : Term → Except String Decay
  | .node "none" [] => pure .none
  | .node "fixed" [] => pure .fixed
  | .node "scalar" [] => pure .scalar
  | .node "vector" [] => pure .vector
  | _ => throw "a value of decay is expected"

def LinearAttention.ofTerm : Term → Except String LinearAttention
  | .node "linear_attention" [(_, heads), (_, keyHeads), (_, size), (_, valueSize), (_, taps), (_, decay), (_, delta),
      (_, negativeEigenvalues), (_, curve), (_, queryNorm), (_, keyNorm), (_, norm), (_, gate)] =>
    return ⟨← Term.toNumber heads, ← Term.toNumber keyHeads, ← Term.toNumber size, ← Term.toNumber valueSize,
      ← Term.toNumber taps, ← Decay.ofTerm decay, ← Term.toFlag delta, ← Term.toFlag negativeEigenvalues, ← Curve.ofTerm curve,
      ← Term.toOptional NormRule.ofTerm queryNorm, ← Term.toOptional NormRule.ofTerm keyNorm,
      ← Term.toOptional NormRule.ofTerm norm, ← Term.toOptional Gate.ofTerm gate⟩
  | _ => throw "a value of linear_attention is expected"

def Neurons.ofTerm : Term → Except String Neurons
  | .node "dense" [(_, count), (_, curve), (_, gated), (_, inputBias), (_, outputBias), (_, limit), (_, offset), (_, norm)] =>
    return ⟨← Term.toNumber count, ← Curve.ofTerm curve, ← Term.toFlag gated, ← Bias.ofTerm inputBias, ← Bias.ofTerm outputBias,
      ← Term.toOptional Term.toDecimal limit, ← Term.toOptional Term.toDecimal offset, ← Term.toOptional NormRule.ofTerm norm⟩
  | _ => throw "a value of neurons is expected"

def Divisor.ofTerm : Term → Except String Divisor
  | .node "one" [] => pure .one
  | .node "chosen" [] => pure .chosen
  | .node "all" [] => pure .all
  | .node "near" [(_, margin)] =>
    return .near (← Term.toDecimal margin)
  | _ => throw "a value of divisor is expected"

def Router.ofTerm : Term → Except String Router
  | .node "router" [(_, experts), (_, top), (_, norm), (_, bias), (_, cap), (_, curve), (_, fromBest), (_, selectionBias),
      (_, groups), (_, divisor), (_, outputGain), (_, biasOnLogit), (_, epsilon)] =>
    return ⟨← Term.toNumber experts, ← Term.toNumber top, ← Term.toOptional NormRule.ofTerm norm, ← Bias.ofTerm bias,
      ← Term.toOptional Term.toDecimal cap, ← Curve.ofTerm curve, ← Term.toFlag fromBest, ← Term.toFlag selectionBias,
      ← Term.toOptional (Term.toPair Term.toNumber Term.toNumber) groups, ← Divisor.ofTerm divisor, ← Factor.ofTerm outputGain,
      ← Term.toFlag biasOnLogit, ← Term.toOptional Term.toDecimal epsilon⟩
  | _ => throw "a value of router is expected"

def Experts.ofTerm : Term → Except String Experts
  | .node "experts" [(_, router), (_, expert), (_, weightOnInput), (_, outputNorm), (_, latent), (_, inputNorm)] =>
    return ⟨← Router.ofTerm router, ← Neurons.ofTerm expert, ← Term.toFlag weightOnInput,
      ← Term.toOptional NormRule.ofTerm outputNorm, ← Term.toOptional Term.toNumber latent,
      ← Term.toOptional NormRule.ofTerm inputNorm⟩
  | _ => throw "a value of experts is expected"

def PooledTiles.ofTerm : Term → Except String PooledTiles
  | .node "pooled_tiles" [(_, tiles), (_, tile), (_, norm), (_, experts), (_, ranks), (_, pool)] =>
    return ⟨← Term.toNumber tiles, ← Neurons.ofTerm tile, ← NormRule.ofTerm norm, ← Term.toNumber experts, ← Term.toNumber ranks,
      ← Term.toNumber pool⟩
  | _ => throw "a value of pooled_tiles is expected"

def Operation.ofTerm : Term → Except String Operation
  | .node "attention" fields => return .attention (← Attention.ofTerm (.node "attention" fields))
  | .node "state_space" fields => return .stateSpace (← StateSpace.ofTerm (.node "state_space" fields))
  | .node "linear_attention" fields => return .linearAttention (← LinearAttention.ofTerm (.node "linear_attention" fields))
  | .node "convolution" [(_, taps), (_, bias)] =>
    return .convolution (← Term.toNumber taps) (← Bias.ofTerm bias)
  | .node "dense" fields => return .dense (← Neurons.ofTerm (.node "dense" fields))
  | .node "layer_embedding" [(_, size), (_, curve)] =>
    return .layerEmbedding (← Term.toNumber size) (← Curve.ofTerm curve)
  | .node "experts" fields => return .experts (← Experts.ofTerm (.node "experts" fields))
  | .node "pooled_tiles" fields => return .pooledTiles (← PooledTiles.ofTerm (.node "pooled_tiles" fields))
  | _ => throw "a value of operation is expected"

def Part.ofTerm : Term → Except String Part
  | .node "part" [(_, before), (_, operation), (_, after), (_, gate), (_, inputGain), (_, outputGain)] =>
    return ⟨← Term.toOptional NormRule.ofTerm before, ← Operation.ofTerm operation, ← Term.toOptional NormRule.ofTerm after,
      ← Term.toOptional Gate.ofTerm gate, ← Factor.ofTerm inputGain, ← Factor.ofTerm outputGain⟩
  | _ => throw "a value of part is expected"

def Block.ofTerm : Term → Except String Block
  | .node "block" [(_, before), (_, parts), (_, after), (_, streamGain), (_, branchGain), (_, resultGain), (_, mapAgain)] =>
    return ⟨← Term.toOptional NormRule.ofTerm before, ← Term.toList Part.ofTerm parts, ← Term.toOptional NormRule.ofTerm after,
      ← Factor.ofTerm streamGain, ← Factor.ofTerm branchGain, ← Factor.ofTerm resultGain, ← Term.toFlag mapAgain⟩
  | _ => throw "a value of block is expected"

def Answerable.ofTerm : Term → Except String Answerable
  | .node "all" [] => pure .all
  | .node "below" [(_, count)] =>
    return .below (← Term.toNumber count)
  | .node "marked" [] => pure .marked
  | _ => throw "a value of answerable is expected"

def Architecture.ofTerm : Term → Except String Architecture
  | .node "architecture" [(_, vocabulary), (_, width), (_, context), (_, answerable), (_, embeddingGain), (_, learnedPositions),
      (_, embeddingNorm), (_, layers), (_, finalNorm), (_, tied), (_, headBias), (_, logitGain), (_, logitCap)] =>
    return ⟨← Term.toNumber vocabulary, ← Term.toNumber width, ← Term.toNumber context, ← Answerable.ofTerm answerable,
      ← Factor.ofTerm embeddingGain, ← Term.toFlag learnedPositions, ← Term.toOptional NormRule.ofTerm embeddingNorm,
      ← Term.toList (Term.toList Block.ofTerm) layers, ← Term.toOptional NormRule.ofTerm finalNorm, ← Term.toFlag tied,
      ← Bias.ofTerm headBias, ← Factor.ofTerm logitGain, ← Term.toOptional Term.toDecimal logitCap⟩
  | _ => throw "a value of architecture is expected"

def Tap.ofTerm : Term → Except String Tap
  | .node "layer" [(_, number)] =>
    return .layer (← Term.toNumber number)
  | .node "output" [] => pure .output
  | _ => throw "a value of tap is expected"

def Anchor.ofTerm : Term → Except String Anchor
  | .node "text_start" [] => pure .textStart
  | .node "text_end" [] => pure .textEnd
  | .node "piece_start" [] => pure .pieceStart
  | .node "word_start" [] => pure .wordStart
  | .node "word_end" [] => pure .wordEnd
  | .node "word_boundary" [] => pure .wordBoundary
  | .node "not_word_boundary" [] => pure .notWordBoundary
  | _ => throw "a value of anchor is expected"

def Regex.ofTerm : Term → Except String Regex
  | .node "empty" [] => pure .empty
  | .node "symbols" [(_, ranges)] =>
    return .symbols (← Term.toList (Term.toPair Term.toNumber Term.toNumber) ranges)
  | .node "anchor" [(_, condition)] =>
    return .anchor (← Anchor.ofTerm condition)
  | .node "sequence" [(_, first), (_, second)] =>
    return .sequence (← Regex.ofTerm first) (← Regex.ofTerm second)
  | .node "choice" [(_, first), (_, second)] =>
    return .choice (← Regex.ofTerm first) (← Regex.ofTerm second)
  | .node "repeated" [(_, body), (_, least), (_, most)] =>
    return .repeated (← Regex.ofTerm body) (← Term.toNumber least) (← Term.toOptional Term.toNumber most)
  | _ => throw "a value of regex is expected"
termination_by structural term => term

def Pooling.ofTerm : Term → Except String Pooling
  | .node "any_position" [] => pure .anyPosition
  | .node "last_token" [] => pure .lastToken
  | .node "after_question" [] => pure .afterQuestion
  | .node "mean" [] => pure .mean
  | _ => throw "a value of pooling is expected"

def Comparison.ofTerm : Term → Except String Comparison
  | .node "sum_at_least" [] => pure .sumAtLeast
  | .node "mean_at_least" [] => pure .meanAtLeast
  | .node "mean_at_most" [] => pure .meanAtMost
  | _ => throw "a value of comparison is expected"

def LinearProbe.ofTerm : Term → Except String LinearProbe
  | .node "probe" [(_, reads), (_, bias), (_, pooling), (_, window), (_, comparison), (_, threshold), (_, count)] =>
    return ⟨← Term.toList Tap.ofTerm reads, ← Term.toFlag bias, ← Pooling.ofTerm pooling, ← Term.toNumber window,
      ← Comparison.ofTerm comparison, ← Term.toOrWeight threshold, ← Term.toOrWeight count⟩
  | _ => throw "a value of linear_probe is expected"

def Side.ofTerm : Term → Except String Side
  | .node "prompt" [] => pure .prompt
  | .node "output" [] => pure .output
  | _ => throw "a value of side is expected"

def Language.ofTerm : Term → Except String Language
  | .node "regex" [(_, expression), (_, joined)] =>
    return .regex (← Regex.ofTerm expression) (← Term.toFlag joined)
  | .node "table" [] => pure .table
  | .node "token_table" [(_, number), (_, states)] =>
    return .tokenTable (← Term.toNumber number) (← Term.toNumber states)
  | _ => throw "a value of language is expected"

def Detector.ofTerm : Term → Except String Detector
  | .node "probe" fields => return .probe (← LinearProbe.ofTerm (.node "probe" fields))
  | .node "answer_is_not" [(_, token)] =>
    return .answerIsNot (← Term.toNumber token)
  | .node "saturation" [] => pure .saturation
  | .node "logit_at_least" [(_, bound)] =>
    return .logitAtLeast (← Term.toInteger bound)
  | .node "logit_at_most" [(_, bound)] =>
    return .logitAtMost (← Term.toInteger bound)
  | .node "pattern" [(_, language), (_, side)] =>
    return .pattern (← Language.ofTerm language) (← Side.ofTerm side)
  | .node "classifier" [(_, model), (_, promptLength), (_, clearToken), (_, commitments)] =>
    return .classifier (← Term.toOptional Term.toText model) (← Term.toNumber promptLength) (← Term.toNumber clearToken)
      (← Term.toOptional Term.toText commitments)
  | .node "piece" [] => pure .piece
  | _ => throw "a value of detector is expected"

def questionTokens.ofTerm : Term → Except String (Option Nat)
  | .node "weight" [] => pure none
  | .node "from" [(_, token)] => return some (← Term.toNumber token)
  | _ => throw "a value of tokens is expected"

def Question.ofTerm : Term → Except String Question
  | .node "question" [(_, length), (_, firstToken)] =>
    return ⟨← Term.toNumber length, ← questionTokens.ofTerm firstToken⟩
  | _ => throw "a value of question is expected"

def Policy.ofTerm : Term → Except String Policy
  | .node "true" [] => pure (.constant true)
  | .node "false" [] => pure (.constant false)
  | .node "bit" [(_, name)] =>
    return .bit (← Term.toText name)
  | .node "negation" [(_, body)] =>
    return .not (← Policy.ofTerm body)
  | .node "conjunction" [(_, first), (_, second)] =>
    return .and (← Policy.ofTerm first) (← Policy.ofTerm second)
  | .node "disjunction" [(_, first), (_, second)] =>
    return .or (← Policy.ofTerm first) (← Policy.ofTerm second)
  | _ => throw "a value of policy is expected"
termination_by structural term => term

def namedDetector.ofTerm : Term → Except String (String × Detector)
  | .node "detector" [(_, name), (_, rule)] => return (← Term.toText name, ← Detector.ofTerm rule)
  | _ => throw "detector expected"

def Safeguards.ofTerm : Term → Except String Safeguards
  | .node "safeguards" [(_, question), (_, detectors), (_, tokenBytes)] =>
    return ⟨← Term.toOptional Question.ofTerm question, ← Term.toList namedDetector.ofTerm detectors,
      ← Term.toOptional Term.toText tokenBytes⟩
  | _ => throw "a value of safeguards is expected"

def ScoredRule.ofTerm : Term → Except String ScoredRule
  | .node "scored" [(_, vocabulary), (_, maximumLength), (_, startToken), (_, unitBits), (_, clip), (_, padding), (_, sumLevels),
      (_, outlierLevels), (_, outlierInterval), (_, endBound)] =>
    return ⟨← Term.toNumber vocabulary, ← Term.toNumber maximumLength, ← Term.toOptional Term.toNumber startToken,
      ← Term.toNumber unitBits, ← Term.toNumber clip, ← Term.toNumber padding, ← Term.toList Term.toNumber sumLevels,
      ← Term.toList Term.toNumber outlierLevels, ← Term.toNumber outlierInterval, ← Term.toNumber endBound⟩
  | _ => throw "a value of scored_rule is expected"

def Decoding.ofTerm : Term → Except String Decoding
  | .node "scored" fields => return .scored (← ScoredRule.ofTerm (.node "scored" fields))
  | .node "unstated" [] => pure .unstated
  | _ => throw "a value of decoding is expected"

def Model.ofTerm : Term → Except String Model
  | .node "model" [(_, architecture), (_, safeguards), (_, policy)] =>
    return ⟨← Architecture.ofTerm architecture, ← Safeguards.ofTerm safeguards, ← Term.toOptional Policy.ofTerm policy⟩
  | _ => throw "a value of model is expected"

def FormatKind.ofTerm : Term → Except String FormatKind
  | .node "real" [] => pure .real
  | .node "integers" [] => pure .integers
  | .node "bfloat16_exact" [] => pure .bfloat16Exact
  | .node "bfloat16_rounded" [] => pure .bfloat16Rounded
  | .node "bfloat16_far" [] => pure .bfloat16Far
  | _ => throw "a value of format_kind is expected"

def FormatName.ofTerm : Term → Except String FormatName
  | .node "format" [(_, kind), (_, bits), (_, constants)] =>
    return ⟨← FormatKind.ofTerm kind, ← Term.toNumber bits, ← Term.toText constants⟩
  | _ => throw "a value of format_name is expected"

def Bound.ofTerm : Term → Except String Bound
  | .node "bound" [(_, .text name), (_, .between low high)] => pure ⟨name, low, high⟩
  | _ => throw "a value of bound is expected"

def Chunks.ofTerm : Term → Except String Chunks
  | .node "chunks" [(_, chains), (_, chunksPerChain), (_, chunkBits)] =>
    return ⟨← Term.toNumber chains, ← Term.toNumber chunksPerChain, ← Term.toNumber chunkBits⟩
  | _ => throw "a value of chunks is expected"

def BatchShape.ofTerm : Term → Except String BatchShape
  | .node "batch" [(_, places), (_, chunks)] =>
    return ⟨← Term.toNumber places, ← Term.toOptional Chunks.ofTerm chunks⟩
  | _ => throw "a value of batch_shape is expected"

def Learned.ofTerm : Term → Except String Learned
  | .node "own_requests" [] => pure .ownRequests
  | .node "mode" [] => pure .mode
  | .node "batch_bound" [] => pure .batchBound
  | .node "order_in_batch" [] => pure .orderInBatch
  | .node "own_scores" [] => pure .ownScores
  | .node "bits" [] => pure .bits
  | .node "other_length_classes" [] => pure .otherLengthClasses
  | .node "unstated" [] => pure .unstated
  | .node "other_chats" [] => pure .otherChats
  | .node "policy_bit" [] => pure .policyBit
  | .node "own_bits" [] => pure .ownBits
  | .node "bits_of" [(_, names)] =>
    return .bitsOf (← Term.toList Term.toText names)
  | _ => throw "a value of learned is expected"

def Statement.ofTerm : Term → Except String Statement
  | .node "statement" [(_, format), (_, frame), (_, architecture), (_, safeguards), (_, batch), (_, decoding), (_, policy),
      (_, clientLearns), (_, bitsShown), (_, flags)] =>
    return ⟨← FormatName.ofTerm format, ← Term.toList Bound.ofTerm frame, ← pure architecture, ← pure safeguards,
      ← Term.toOptional BatchShape.ofTerm batch, ← Decoding.ofTerm decoding, ← Term.toOptional Policy.ofTerm policy,
      ← Term.toList Learned.ofTerm clientLearns, ← Term.toList Learned.ofTerm bitsShown, ← Term.toList Policy.ofTerm flags⟩
  | _ => throw "a value of statement is expected"

end StatementLanguage
