-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Codec.lean: the normal form of a program as a term. Each node of the grammar has one builder, whose arguments are terms and whose
default arguments are the defaults of the grammar; patterns are written with the same builders.
-/
import Language.Model

set_option autoImplicit false

namespace StatementLanguage

def Constant.toTerm : Constant → Term
  | .value number => .decimal number
  | .weight => .word "weight"
attribute [simp] Constant.toTerm.eq_1 Constant.toTerm.eq_2
@[simp] theorem Constant.admits_weight (values : String → Nat) (x : Constant) :
    Term.admits values (.node "weight" []) x.toTerm = (x == .weight) := by
  cases x <;> simp

@[simp] def rootNode (size : Term) : Term :=
  .node "root" [("size", size)]
@[simp] def inverseRootNode (size : Term) : Term :=
  .node "inverse_root" [("size", size)]
def Factor.toTerm : Factor → Term
  | .one => .word "one"
  | .value number => .decimal number
  | .root size => rootNode (.number size)
  | .inverseRoot size => inverseRootNode (.number size)
  | .scalar => .word "scalar"
  | .vector => .word "vector"
  | .onePlusVector => .word "one_plus_vector"
  | .sigmoid => .word "sigmoid"
  | .sigmoidComplement => .word "sigmoid_complement"
attribute [simp] Factor.toTerm.eq_1 Factor.toTerm.eq_2 Factor.toTerm.eq_3 Factor.toTerm.eq_4 Factor.toTerm.eq_5
  Factor.toTerm.eq_6 Factor.toTerm.eq_7 Factor.toTerm.eq_8 Factor.toTerm.eq_9
@[simp] theorem Factor.admits_one (values : String → Nat) (x : Factor) :
    Term.admits values (.node "one" []) x.toTerm = (x == .one) := by
  cases x <;> simp
@[simp] theorem Factor.admits_scalar (values : String → Nat) (x : Factor) :
    Term.admits values (.node "scalar" []) x.toTerm = (x == .scalar) := by
  cases x <;> simp
@[simp] theorem Factor.admits_vector (values : String → Nat) (x : Factor) :
    Term.admits values (.node "vector" []) x.toTerm = (x == .vector) := by
  cases x <;> simp
@[simp] theorem Factor.admits_onePlusVector (values : String → Nat) (x : Factor) :
    Term.admits values (.node "one_plus_vector" []) x.toTerm = (x == .onePlusVector) := by
  cases x <;> simp
@[simp] theorem Factor.admits_sigmoid (values : String → Nat) (x : Factor) :
    Term.admits values (.node "sigmoid" []) x.toTerm = (x == .sigmoid) := by
  cases x <;> simp
@[simp] theorem Factor.admits_sigmoidComplement (values : String → Nat) (x : Factor) :
    Term.admits values (.node "sigmoid_complement" []) x.toTerm = (x == .sigmoidComplement) := by
  cases x <;> simp
@[simp] theorem Factor.admits_root (values : String → Nat) (fields : List (String × Term)) (x : Factor) :
    Term.admits values (.node "root" fields) x.toTerm = true ↔ ∃ size, x = .root size ∧
      Term.admits values (.node "root" fields) (rootNode (.number size)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Factor.admits_inverseRoot (values : String → Nat) (fields : List (String × Term)) (x : Factor) :
    Term.admits values (.node "inverse_root" fields) x.toTerm = true ↔ ∃ size, x = .inverseRoot size ∧
      Term.admits values (.node "inverse_root" fields) (inverseRootNode (.number size)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Factor.none_ne (values : String → Nat) (x : Factor) :
    Term.admits values (.node "none" []) x.toTerm = false := by
  cases x <;> simp

def Bias.toTerm : Bias → Term
  | .none => .word "none"
  | .vector => .word "vector"
attribute [simp] Bias.toTerm.eq_1 Bias.toTerm.eq_2
@[simp] theorem Bias.admits_none (values : String → Nat) (x : Bias) :
    Term.admits values (.node "none" []) x.toTerm = (x == .none) := by
  cases x <;> simp
@[simp] theorem Bias.admits_vector (values : String → Nat) (x : Bias) :
    Term.admits values (.node "vector" []) x.toTerm = (x == .vector) := by
  cases x <;> simp

def NormSource.toTerm : NormSource → Term
  | .own => .word "own"
  | .allHeads => .word "all_heads"
  | .map => .word "map"
attribute [simp] NormSource.toTerm.eq_1 NormSource.toTerm.eq_2 NormSource.toTerm.eq_3
@[simp] theorem NormSource.admits_own (values : String → Nat) (x : NormSource) :
    Term.admits values (.node "own" []) x.toTerm = (x == .own) := by
  cases x <;> simp
@[simp] theorem NormSource.admits_allHeads (values : String → Nat) (x : NormSource) :
    Term.admits values (.node "all_heads" []) x.toTerm = (x == .allHeads) := by
  cases x <;> simp
@[simp] theorem NormSource.admits_map (values : String → Nat) (x : NormSource) :
    Term.admits values (.node "map" []) x.toTerm = (x == .map) := by
  cases x <;> simp

@[simp] def normNode (centred : Term := .word "false") (epsilon : Term) (gain : Term := .word "vector")
    (bias count : Term := .word "none") (source : Term := .word "own") (floor : Term := .word "false")
    (gateRank : Term := .word "none") : Term :=
  .node "norm" [("centred", centred), ("epsilon", epsilon), ("gain", gain), ("bias", bias), ("count", count), ("source", source),
    ("floor", floor), ("gate_rank", gateRank)]
@[simp] def NormRule.toTerm (x : NormRule) : Term :=
  normNode (.flag x.centred) x.epsilon.toTerm x.gain.toTerm x.bias.toTerm (.optional .number x.count) x.source.toTerm
    (.flag x.floor) (.optional .number x.gateRank)

@[simp] def headNormNode (rule : Term) (afterRotation byHead : Term := .word "false") : Term :=
  .node "head_norm" [("rule", rule), ("after_rotation", afterRotation), ("by_head", byHead)]
@[simp] def HeadNorm.toTerm (x : HeadNorm) : Term :=
  headNormNode x.rule.toTerm (.flag x.afterRotation) (.flag x.byHead)

@[simp] def ratioNode (headsPerGroup : Term) : Term :=
  .node "ratio" [("heads_per_group", headsPerGroup)]
@[simp] def listedNode (groups : Term) : Term :=
  .node "listed" [("groups", groups)]
def Grouping.toTerm : Grouping → Term
  | .even => .word "even"
  | .ratio headsPerGroup => ratioNode (.number headsPerGroup)
  | .listed groups => listedNode (.listOf (.optional .number) groups)
attribute [simp] Grouping.toTerm.eq_1 Grouping.toTerm.eq_2 Grouping.toTerm.eq_3
@[simp] theorem Grouping.admits_even (values : String → Nat) (x : Grouping) :
    Term.admits values (.node "even" []) x.toTerm = (x == .even) := by
  cases x <;> simp
@[simp] theorem Grouping.admits_ratio (values : String → Nat) (fields : List (String × Term)) (x : Grouping) :
    Term.admits values (.node "ratio" fields) x.toTerm = true ↔ ∃ headsPerGroup, x = .ratio headsPerGroup ∧
      Term.admits values (.node "ratio" fields) (ratioNode (.number headsPerGroup)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Grouping.admits_listed (values : String → Nat) (fields : List (String × Term)) (x : Grouping) :
    Term.admits values (.node "listed" fields) x.toTerm = true ↔ ∃ groups, x = .listed groups ∧
      Term.admits values (.node "listed" fields) (listedNode (.listOf (.optional .number) groups)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

def Pairing.toTerm : Pairing → Term
  | .neighbours => .word "neighbours"
  | .halves => .word "halves"
attribute [simp] Pairing.toTerm.eq_1 Pairing.toTerm.eq_2
@[simp] theorem Pairing.admits_neighbours (values : String → Nat) (x : Pairing) :
    Term.admits values (.node "neighbours" []) x.toTerm = (x == .neighbours) := by
  cases x <;> simp
@[simp] theorem Pairing.admits_halves (values : String → Nat) (x : Pairing) :
    Term.admits values (.node "halves" []) x.toTerm = (x == .halves) := by
  cases x <;> simp

@[simp] def linearNode (factor : Term) : Term :=
  .node "linear" [("factor", factor)]
@[simp] def llama3Node (factor lowFrequency highFrequency originalContext : Term) : Term :=
  .node "llama3" [("factor", factor), ("low_frequency", lowFrequency), ("high_frequency", highFrequency),
    ("original_context", originalContext)]
@[simp] def yarnNode (factor fast slow attentionFactor originalContext truncate : Term) : Term :=
  .node "yarn" [("factor", factor), ("fast", fast), ("slow", slow), ("attention_factor", attentionFactor),
    ("original_context", originalContext), ("truncate", truncate)]
@[simp] def byPairNode (attentionFactor : Term) : Term :=
  .node "by_pair" [("attention_factor", attentionFactor)]
def RotaryScaling.toTerm : RotaryScaling → Term
  | .none => .word "none"
  | .linear factor => linearNode (.decimal factor)
  | .llama3 factor lowFrequency highFrequency originalContext => llama3Node (.decimal factor) (.decimal lowFrequency)
      (.decimal highFrequency) (.number originalContext)
  | .yarn factor fast slow attentionFactor originalContext truncate => yarnNode (.decimal factor) (.decimal fast)
      (.decimal slow) (.decimal attentionFactor) (.number originalContext) (.flag truncate)
  | .byPair attentionFactor => byPairNode (.decimal attentionFactor)
attribute [simp] RotaryScaling.toTerm.eq_1 RotaryScaling.toTerm.eq_2 RotaryScaling.toTerm.eq_3 RotaryScaling.toTerm.eq_4
  RotaryScaling.toTerm.eq_5
@[simp] theorem RotaryScaling.admits_none (values : String → Nat) (x : RotaryScaling) :
    Term.admits values (.node "none" []) x.toTerm = (x == .none) := by
  cases x <;> simp
@[simp] theorem RotaryScaling.admits_linear (values : String → Nat) (fields : List (String × Term)) (x : RotaryScaling) :
    Term.admits values (.node "linear" fields) x.toTerm = true ↔ ∃ factor, x = .linear factor ∧
      Term.admits values (.node "linear" fields) (linearNode (.decimal factor)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem RotaryScaling.admits_llama3 (values : String → Nat) (fields : List (String × Term)) (x : RotaryScaling) :
    Term.admits values (.node "llama3" fields) x.toTerm = true ↔ ∃ factor lowFrequency highFrequency originalContext, x = .llama3 factor lowFrequency highFrequency originalContext ∧
      Term.admits values (.node "llama3" fields) (llama3Node (.decimal factor) (.decimal lowFrequency) (.decimal highFrequency)
        (.number originalContext)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, _, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, _, _, rfl, h⟩ | simp at h
@[simp] theorem RotaryScaling.admits_yarn (values : String → Nat) (fields : List (String × Term)) (x : RotaryScaling) :
    Term.admits values (.node "yarn" fields) x.toTerm = true ↔ ∃ factor fast slow attentionFactor originalContext truncate, x = .yarn factor fast slow attentionFactor originalContext truncate ∧
      Term.admits values (.node "yarn" fields) (yarnNode (.decimal factor) (.decimal fast) (.decimal slow)
        (.decimal attentionFactor) (.number originalContext) (.flag truncate)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, _, _, _, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, _, _, _, _, rfl, h⟩ | simp at h
@[simp] theorem RotaryScaling.admits_byPair (values : String → Nat) (fields : List (String × Term)) (x : RotaryScaling) :
    Term.admits values (.node "by_pair" fields) x.toTerm = true ↔ ∃ attentionFactor, x = .byPair attentionFactor ∧
      Term.admits values (.node "by_pair" fields) (byPairNode (.decimal attentionFactor)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def moduloNode (n : Term) : Term :=
  .node "modulo" [("n", n)]
def Column.toTerm : Column → Term
  | .position => .word "position"
  | .modulo n => moduloNode (.number n)
attribute [simp] Column.toTerm.eq_1 Column.toTerm.eq_2
@[simp] theorem Column.admits_position (values : String → Nat) (x : Column) :
    Term.admits values (.node "position" []) x.toTerm = (x == .position) := by
  cases x <;> simp
@[simp] theorem Column.admits_modulo (values : String → Nat) (fields : List (String × Term)) (x : Column) :
    Term.admits values (.node "modulo" fields) x.toTerm = true ↔ ∃ n, x = .modulo n ∧
      Term.admits values (.node "modulo" fields) (moduloNode (.number n)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def rotaryNode (base start turned period pairing scaling : Term) : Term :=
  .node "rotary" [("base", base), ("start", start), ("turned", turned), ("period", period), ("pairing", pairing),
    ("scaling", scaling)]
@[simp] def tableNode (perLayer sets column : Term) : Term :=
  .node "table" [("per_layer", perLayer), ("sets", sets), ("column", column)]
def Position.toTerm : Position → Term
  | .none => .word "none"
  | .rotary base start turned period pairing scaling => rotaryNode (.decimal base) (.number start) (.number turned)
      (.number period) pairing.toTerm scaling.toTerm
  | .table perLayer sets column => tableNode (.flag perLayer) (.number sets) column.toTerm
  | .linearBias => .word "linear_bias"
attribute [simp] Position.toTerm.eq_1 Position.toTerm.eq_2 Position.toTerm.eq_3 Position.toTerm.eq_4
@[simp] theorem Position.admits_none (values : String → Nat) (x : Position) :
    Term.admits values (.node "none" []) x.toTerm = (x == .none) := by
  cases x <;> simp
@[simp] theorem Position.admits_linearBias (values : String → Nat) (x : Position) :
    Term.admits values (.node "linear_bias" []) x.toTerm = (x == .linearBias) := by
  cases x <;> simp
@[simp] theorem Position.admits_rotary (values : String → Nat) (fields : List (String × Term)) (x : Position) :
    Term.admits values (.node "rotary" fields) x.toTerm = true ↔ ∃ base start turned period pairing scaling, x = .rotary base start turned period pairing scaling ∧
      Term.admits values (.node "rotary" fields) (rotaryNode (.decimal base) (.number start) (.number turned) (.number period)
        pairing.toTerm scaling.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, _, _, _, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, _, _, _, _, rfl, h⟩ | simp at h
@[simp] theorem Position.admits_table (values : String → Nat) (fields : List (String × Term)) (x : Position) :
    Term.admits values (.node "table" fields) x.toTerm = true ↔ ∃ perLayer sets column, x = .table perLayer sets column ∧
      Term.admits values (.node "table" fields) (tableNode (.flag perLayer) (.number sets) column.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, _, rfl, h⟩ | simp at h

@[simp] def queryFactorNode (slope step offset : Term) (byHead power byStep : Term := .word "false") : Term :=
  .node "query_factor" [("slope", slope), ("step", step), ("offset", offset), ("by_head", byHead), ("power", power),
    ("by_step", byStep)]
@[simp] def QueryFactor.toTerm (x : QueryFactor) : Term :=
  queryFactorNode x.slope.toTerm (.number x.step) (.number x.offset) (.flag x.byHead) (.flag x.power) (.flag x.byStep)

@[simp] def windowNode (length : Term) : Term :=
  .node "window" [("length", length)]
@[simp] def chunkNode (length : Term) : Term :=
  .node "chunk" [("length", length)]
def Span.toTerm : Span → Term
  | .all => .word "all"
  | .window length => windowNode (.number length)
  | .chunk length => chunkNode (.number length)
  | .byDistance => .word "by_distance"
attribute [simp] Span.toTerm.eq_1 Span.toTerm.eq_2 Span.toTerm.eq_3 Span.toTerm.eq_4
@[simp] theorem Span.admits_all (values : String → Nat) (x : Span) :
    Term.admits values (.node "all" []) x.toTerm = (x == .all) := by
  cases x <;> simp
@[simp] theorem Span.admits_byDistance (values : String → Nat) (x : Span) :
    Term.admits values (.node "by_distance" []) x.toTerm = (x == .byDistance) := by
  cases x <;> simp
@[simp] theorem Span.admits_window (values : String → Nat) (fields : List (String × Term)) (x : Span) :
    Term.admits values (.node "window" fields) x.toTerm = true ↔ ∃ length, x = .window length ∧
      Term.admits values (.node "window" fields) (windowNode (.number length)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Span.admits_chunk (values : String → Nat) (fields : List (String × Term)) (x : Span) :
    Term.admits values (.node "chunk" fields) x.toTerm = true ↔ ∃ length, x = .chunk length ∧
      Term.admits values (.node "chunk" fields) (chunkNode (.number length)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

def FirstSeen.toTerm : FirstSeen → Term
  | .bySpan => .word "by_span"
  | .always => .word "always"
attribute [simp] FirstSeen.toTerm.eq_1 FirstSeen.toTerm.eq_2
@[simp] theorem FirstSeen.admits_bySpan (values : String → Nat) (x : FirstSeen) :
    Term.admits values (.node "by_span" []) x.toTerm = (x == .bySpan) := by
  cases x <;> simp
@[simp] theorem FirstSeen.admits_always (values : String → Nat) (x : FirstSeen) :
    Term.admits values (.node "always" []) x.toTerm = (x == .always) := by
  cases x <;> simp

@[simp] def maskNode (span : Term := .word "all") (first : Term := .word "by_span") : Term :=
  .node "mask" [("span", span), ("first", first)]
@[simp] def Mask.toTerm (x : Mask) : Term :=
  maskNode x.span.toTerm x.first.toTerm

@[simp] def latentNode (rank norm : Term) (withPlain : Term := .word "false") : Term :=
  .node "latent" [("rank", rank), ("norm", norm), ("with_plain", withPlain)]
@[simp] def Latent.toTerm (x : Latent) : Term :=
  latentNode (.number x.rank) (.optional NormRule.toTerm x.norm) (.flag x.withPlain)

@[simp] def latentKeysNode (row shared : Term) : Term :=
  .node "latent_keys" [("row", row), ("shared", shared)]
def KeysAndValues.toTerm : KeysAndValues → Term
  | .direct => .word "direct"
  | .valuesFromKeys => .word "values_from_keys"
  | .latent row shared => latentKeysNode row.toTerm (.number shared)
attribute [simp] KeysAndValues.toTerm.eq_1 KeysAndValues.toTerm.eq_2 KeysAndValues.toTerm.eq_3
@[simp] theorem KeysAndValues.admits_direct (values : String → Nat) (x : KeysAndValues) :
    Term.admits values (.node "direct" []) x.toTerm = (x == .direct) := by
  cases x <;> simp
@[simp] theorem KeysAndValues.admits_valuesFromKeys (values : String → Nat) (x : KeysAndValues) :
    Term.admits values (.node "values_from_keys" []) x.toTerm = (x == .valuesFromKeys) := by
  cases x <;> simp
@[simp] theorem KeysAndValues.admits_latent (values : String → Nat) (fields : List (String × Term)) (x : KeysAndValues) :
    Term.admits values (.node "latent_keys" fields) x.toTerm = true ↔ ∃ row shared, x = .latent row shared ∧
      Term.admits values (.node "latent_keys" fields) (latentKeysNode row.toTerm (.number shared)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h

@[simp] def indexerNode (heads size top : Term) (fromQueryLatent : Term := .word "false")
    (inputNorm keyNorm position queryFactor : Term := .word "none") : Term :=
  .node "indexer" [("heads", heads), ("size", size), ("top", top), ("from_query_latent", fromQueryLatent),
    ("input_norm", inputNorm), ("key_norm", keyNorm), ("position", position), ("query_factor", queryFactor)]
@[simp] def Indexer.toTerm (x : Indexer) : Term :=
  indexerNode (.number x.heads) (.number x.size) (.number x.top) (.flag x.fromQueryLatent)
    (.optional NormRule.toTerm x.inputNorm) (.optional NormRule.toTerm x.keyNorm) x.position.toTerm
    (.optional QueryFactor.toTerm x.queryFactor)

@[simp] def asInLayerNode (layer : Term) : Term :=
  .node "as_in_layer" [("layer", layer)]
def Selection.toTerm : Selection → Term
  | .none => .word "none"
  | .indexer rule => rule.toTerm
  | .asInLayer layer => asInLayerNode (.number layer)
  | .asBefore => .word "as_before"
attribute [simp] Selection.toTerm.eq_1 Selection.toTerm.eq_2 Selection.toTerm.eq_3 Selection.toTerm.eq_4
@[simp] theorem Selection.admits_none (values : String → Nat) (x : Selection) :
    Term.admits values (.node "none" []) x.toTerm = (x == .none) := by
  cases x <;> simp
@[simp] theorem Selection.admits_asBefore (values : String → Nat) (x : Selection) :
    Term.admits values (.node "as_before" []) x.toTerm = (x == .asBefore) := by
  cases x <;> simp
@[simp] theorem Selection.admits_indexer (values : String → Nat) (fields : List (String × Term)) (x : Selection) :
    Term.admits values (.node "indexer" fields) x.toTerm = true ↔ ∃ rule, x = .indexer rule ∧
      Term.admits values (.node "indexer" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Selection.admits_asInLayer (values : String → Nat) (fields : List (String × Term)) (x : Selection) :
    Term.admits values (.node "as_in_layer" fields) x.toTerm = true ↔ ∃ layer, x = .asInLayer layer ∧
      Term.admits values (.node "as_in_layer" fields) (asInLayerNode (.number layer)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def swishNode (slope : Term) : Term :=
  .node "swish" [("slope", slope)]
def Curve.toTerm : Curve → Term
  | .identity => .word "identity"
  | .relu => .word "relu"
  | .reluSquared => .word "relu_squared"
  | .silu => .word "silu"
  | .swish slope => swishNode (.decimal slope)
  | .geluTanh => .word "gelu_tanh"
  | .geluErf => .word "gelu_erf"
  | .sigmoid => .word "sigmoid"
  | .softplus => .word "softplus"
  | .exponential => .word "exponential"
  | .xielu => .word "xielu"
  | .ofFormat => .word "of_format"
  | .table => .word "table"
attribute [simp] Curve.toTerm.eq_1 Curve.toTerm.eq_2 Curve.toTerm.eq_3 Curve.toTerm.eq_4 Curve.toTerm.eq_5 Curve.toTerm.eq_6
  Curve.toTerm.eq_7 Curve.toTerm.eq_8 Curve.toTerm.eq_9 Curve.toTerm.eq_10 Curve.toTerm.eq_11 Curve.toTerm.eq_12
  Curve.toTerm.eq_13
@[simp] theorem Curve.admits_identity (values : String → Nat) (x : Curve) :
    Term.admits values (.node "identity" []) x.toTerm = (x == .identity) := by
  cases x <;> simp
@[simp] theorem Curve.admits_relu (values : String → Nat) (x : Curve) :
    Term.admits values (.node "relu" []) x.toTerm = (x == .relu) := by
  cases x <;> simp
@[simp] theorem Curve.admits_reluSquared (values : String → Nat) (x : Curve) :
    Term.admits values (.node "relu_squared" []) x.toTerm = (x == .reluSquared) := by
  cases x <;> simp
@[simp] theorem Curve.admits_silu (values : String → Nat) (x : Curve) :
    Term.admits values (.node "silu" []) x.toTerm = (x == .silu) := by
  cases x <;> simp
@[simp] theorem Curve.admits_geluTanh (values : String → Nat) (x : Curve) :
    Term.admits values (.node "gelu_tanh" []) x.toTerm = (x == .geluTanh) := by
  cases x <;> simp
@[simp] theorem Curve.admits_geluErf (values : String → Nat) (x : Curve) :
    Term.admits values (.node "gelu_erf" []) x.toTerm = (x == .geluErf) := by
  cases x <;> simp
@[simp] theorem Curve.admits_sigmoid (values : String → Nat) (x : Curve) :
    Term.admits values (.node "sigmoid" []) x.toTerm = (x == .sigmoid) := by
  cases x <;> simp
@[simp] theorem Curve.admits_softplus (values : String → Nat) (x : Curve) :
    Term.admits values (.node "softplus" []) x.toTerm = (x == .softplus) := by
  cases x <;> simp
@[simp] theorem Curve.admits_exponential (values : String → Nat) (x : Curve) :
    Term.admits values (.node "exponential" []) x.toTerm = (x == .exponential) := by
  cases x <;> simp
@[simp] theorem Curve.admits_xielu (values : String → Nat) (x : Curve) :
    Term.admits values (.node "xielu" []) x.toTerm = (x == .xielu) := by
  cases x <;> simp
@[simp] theorem Curve.admits_ofFormat (values : String → Nat) (x : Curve) :
    Term.admits values (.node "of_format" []) x.toTerm = (x == .ofFormat) := by
  cases x <;> simp
@[simp] theorem Curve.admits_table (values : String → Nat) (x : Curve) :
    Term.admits values (.node "table" []) x.toTerm = (x == .table) := by
  cases x <;> simp
@[simp] theorem Curve.admits_swish (values : String → Nat) (fields : List (String × Term)) (x : Curve) :
    Term.admits values (.node "swish" fields) x.toTerm = true ↔ ∃ slope, x = .swish slope ∧
      Term.admits values (.node "swish" fields) (swishNode (.decimal slope)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def gateNode (curve : Term) (perHead fromQueryLatent : Term := .word "false") (bias : Term := .word "none") : Term :=
  .node "gate" [("curve", curve), ("per_head", perHead), ("from_query_latent", fromQueryLatent), ("bias", bias)]
@[simp] def Gate.toTerm (x : Gate) : Term :=
  gateNode x.curve.toTerm (.flag x.perHead) (.flag x.fromQueryLatent) x.bias.toTerm

@[simp] def attentionNode (heads keyHeads size : Term) (valueSize : Term := .word "none") (grouping : Term := .word "even")
    (query : Term := .word "none") (keys : Term := .word "direct")
    (keysOfLayer queryBias keyBias valueBias outputBias queryNorm keyNorm valueNorm clamp : Term := .word "none")
    (position : Term) (queryFactor scale cap : Term := .word "none") (mask : Term := maskNode)
    (selection : Term := .word "none") (sink firstIsWeight : Term := .word "false") (gate outputNorm : Term := .word "none")
    (scoreCurve : Term := .word "exponential") (mixedScores : Term := .word "false") : Term :=
  .node "attention" [("heads", heads), ("key_heads", keyHeads), ("size", size), ("value_size", valueSize),
    ("grouping", grouping), ("query", query), ("keys", keys), ("keys_of_layer", keysOfLayer), ("query_bias", queryBias),
    ("key_bias", keyBias), ("value_bias", valueBias), ("output_bias", outputBias), ("query_norm", queryNorm),
    ("key_norm", keyNorm), ("value_norm", valueNorm), ("clamp", clamp), ("position", position), ("query_factor", queryFactor),
    ("scale", scale), ("cap", cap), ("mask", mask), ("selection", selection), ("sink", sink), ("first_is_weight", firstIsWeight),
    ("gate", gate), ("output_norm", outputNorm), ("score_curve", scoreCurve), ("mixed_scores", mixedScores)]
@[simp] def Attention.toTerm (x : Attention) : Term :=
  attentionNode (.number x.heads) (.number x.keyHeads) (.number x.size) (.optional .number x.valueSize) x.grouping.toTerm
    (.optional Latent.toTerm x.query) x.keys.toTerm (.optional .number x.keysOfLayer) x.queryBias.toTerm x.keyBias.toTerm
    x.valueBias.toTerm x.outputBias.toTerm (.optional HeadNorm.toTerm x.queryNorm) (.optional HeadNorm.toTerm x.keyNorm)
    (.optional HeadNorm.toTerm x.valueNorm) (.optional .decimal x.clamp) x.position.toTerm
    (.optional QueryFactor.toTerm x.queryFactor) (.optional Factor.toTerm x.scale) (.optional .decimal x.cap) x.mask.toTerm
    x.selection.toTerm (.flag x.sink) (.flag x.firstIsWeight) (.optional Gate.toTerm x.gate)
    (.optional HeadNorm.toTerm x.outputNorm) x.scoreCurve.toTerm (.flag x.mixedScores)

@[simp] def stateSpaceNode (heads size groups state taps : Term) (normGroups : Term := .word "none")
    (curve gateCurve : Term := .word "silu") (stepCurve : Term := .word "softplus") (decayCurve : Term := .word "exponential")
    (norm : Term) (normBeforeGate : Term := .word "false") (tapBias : Term := .word "vector")
    (bias leastStep largestStep selective : Term := .word "none") : Term :=
  .node "state_space" [("heads", heads), ("size", size), ("groups", groups), ("state", state), ("taps", taps),
    ("norm_groups", normGroups), ("curve", curve), ("gate_curve", gateCurve), ("step_curve", stepCurve),
    ("decay_curve", decayCurve), ("norm", norm), ("norm_before_gate", normBeforeGate), ("tap_bias", tapBias), ("bias", bias),
    ("least_step", leastStep), ("largest_step", largestStep), ("selective", selective)]
@[simp] def StateSpace.toTerm (x : StateSpace) : Term :=
  stateSpaceNode (.number x.heads) (.number x.size) (.number x.groups) (.number x.state) (.number x.taps)
    (.optional .number x.normGroups) x.curve.toTerm x.gateCurve.toTerm x.stepCurve.toTerm x.decayCurve.toTerm
    (.optional NormRule.toTerm x.norm) (.flag x.normBeforeGate) x.tapBias.toTerm x.bias.toTerm (.optional .decimal x.leastStep)
    (.optional .decimal x.largestStep) (.optional Latent.toTerm x.selective)

def Decay.toTerm : Decay → Term
  | .none => .word "none"
  | .fixed => .word "fixed"
  | .scalar => .word "scalar"
  | .vector => .word "vector"
attribute [simp] Decay.toTerm.eq_1 Decay.toTerm.eq_2 Decay.toTerm.eq_3 Decay.toTerm.eq_4
@[simp] theorem Decay.admits_none (values : String → Nat) (x : Decay) :
    Term.admits values (.node "none" []) x.toTerm = (x == .none) := by
  cases x <;> simp
@[simp] theorem Decay.admits_fixed (values : String → Nat) (x : Decay) :
    Term.admits values (.node "fixed" []) x.toTerm = (x == .fixed) := by
  cases x <;> simp
@[simp] theorem Decay.admits_scalar (values : String → Nat) (x : Decay) :
    Term.admits values (.node "scalar" []) x.toTerm = (x == .scalar) := by
  cases x <;> simp
@[simp] theorem Decay.admits_vector (values : String → Nat) (x : Decay) :
    Term.admits values (.node "vector" []) x.toTerm = (x == .vector) := by
  cases x <;> simp

@[simp] def linearAttentionNode (heads keyHeads size valueSize taps decay delta : Term)
    (negativeEigenvalues : Term := .word "false") (curve : Term := .word "silu")
    (queryNorm keyNorm norm gate : Term := .word "none") : Term :=
  .node "linear_attention" [("heads", heads), ("key_heads", keyHeads), ("size", size), ("value_size", valueSize), ("taps", taps),
    ("decay", decay), ("delta", delta), ("negative_eigenvalues", negativeEigenvalues), ("curve", curve),
    ("query_norm", queryNorm), ("key_norm", keyNorm), ("norm", norm), ("gate", gate)]
@[simp] def LinearAttention.toTerm (x : LinearAttention) : Term :=
  linearAttentionNode (.number x.heads) (.number x.keyHeads) (.number x.size) (.number x.valueSize) (.number x.taps)
    x.decay.toTerm (.flag x.delta) (.flag x.negativeEigenvalues) x.curve.toTerm (.optional NormRule.toTerm x.queryNorm)
    (.optional NormRule.toTerm x.keyNorm) (.optional NormRule.toTerm x.norm) (.optional Gate.toTerm x.gate)

@[simp] def denseNode (count curve : Term) (gated : Term := .word "true")
    (inputBias outputBias limit offset norm : Term := .word "none") : Term :=
  .node "dense" [("count", count), ("curve", curve), ("gated", gated), ("input_bias", inputBias), ("output_bias", outputBias),
    ("limit", limit), ("offset", offset), ("norm", norm)]
@[simp] def Neurons.toTerm (x : Neurons) : Term :=
  denseNode (.number x.count) x.curve.toTerm (.flag x.gated) x.inputBias.toTerm x.outputBias.toTerm (.optional .decimal x.limit)
    (.optional .decimal x.offset) (.optional NormRule.toTerm x.norm)

@[simp] def nearNode (margin : Term) : Term :=
  .node "near" [("margin", margin)]
def Divisor.toTerm : Divisor → Term
  | .one => .word "one"
  | .chosen => .word "chosen"
  | .all => .word "all"
  | .near margin => nearNode (.decimal margin)
attribute [simp] Divisor.toTerm.eq_1 Divisor.toTerm.eq_2 Divisor.toTerm.eq_3 Divisor.toTerm.eq_4
@[simp] theorem Divisor.admits_one (values : String → Nat) (x : Divisor) :
    Term.admits values (.node "one" []) x.toTerm = (x == .one) := by
  cases x <;> simp
@[simp] theorem Divisor.admits_chosen (values : String → Nat) (x : Divisor) :
    Term.admits values (.node "chosen" []) x.toTerm = (x == .chosen) := by
  cases x <;> simp
@[simp] theorem Divisor.admits_all (values : String → Nat) (x : Divisor) :
    Term.admits values (.node "all" []) x.toTerm = (x == .all) := by
  cases x <;> simp
@[simp] theorem Divisor.admits_near (values : String → Nat) (fields : List (String × Term)) (x : Divisor) :
    Term.admits values (.node "near" fields) x.toTerm = true ↔ ∃ margin, x = .near margin ∧
      Term.admits values (.node "near" fields) (nearNode (.decimal margin)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def routerNode (experts top : Term) (norm bias cap : Term := .word "none") (curve : Term)
    (fromBest selectionBias : Term := .word "false") (groups : Term := .word "none") (divisor : Term)
    (outputGain : Term := .word "one") (biasOnLogit : Term := .word "false") (epsilon : Term := .word "none") : Term :=
  .node "router" [("experts", experts), ("top", top), ("norm", norm), ("bias", bias), ("cap", cap), ("curve", curve),
    ("from_best", fromBest), ("selection_bias", selectionBias), ("groups", groups), ("divisor", divisor),
    ("output_gain", outputGain), ("bias_on_logit", biasOnLogit), ("epsilon", epsilon)]
@[simp] def Router.toTerm (x : Router) : Term :=
  routerNode (.number x.experts) (.number x.top) (.optional NormRule.toTerm x.norm) x.bias.toTerm (.optional .decimal x.cap)
    x.curve.toTerm (.flag x.fromBest) (.flag x.selectionBias) (.optional (.pair .number .number) x.groups) x.divisor.toTerm
    x.outputGain.toTerm (.flag x.biasOnLogit) (.optional .decimal x.epsilon)

@[simp] def expertsNode (router expert : Term) (weightOnInput : Term := .word "false")
    (outputNorm latent inputNorm : Term := .word "none") : Term :=
  .node "experts" [("router", router), ("expert", expert), ("weight_on_input", weightOnInput), ("output_norm", outputNorm),
    ("latent", latent), ("input_norm", inputNorm)]
@[simp] def Experts.toTerm (x : Experts) : Term :=
  expertsNode x.router.toTerm x.expert.toTerm (.flag x.weightOnInput) (.optional NormRule.toTerm x.outputNorm)
    (.optional .number x.latent) (.optional NormRule.toTerm x.inputNorm)

@[simp] def pooledTilesNode (tiles tile norm experts ranks pool : Term) : Term :=
  .node "pooled_tiles" [("tiles", tiles), ("tile", tile), ("norm", norm), ("experts", experts), ("ranks", ranks), ("pool", pool)]
@[simp] def PooledTiles.toTerm (x : PooledTiles) : Term :=
  pooledTilesNode (.number x.tiles) x.tile.toTerm x.norm.toTerm (.number x.experts) (.number x.ranks) (.number x.pool)

@[simp] def convolutionNode (taps bias : Term) : Term :=
  .node "convolution" [("taps", taps), ("bias", bias)]
@[simp] def layerEmbeddingNode (size curve : Term) : Term :=
  .node "layer_embedding" [("size", size), ("curve", curve)]
def Operation.toTerm : Operation → Term
  | .attention rule => rule.toTerm
  | .stateSpace rule => rule.toTerm
  | .linearAttention rule => rule.toTerm
  | .convolution taps bias => convolutionNode (.number taps) bias.toTerm
  | .dense rule => rule.toTerm
  | .layerEmbedding size curve => layerEmbeddingNode (.number size) curve.toTerm
  | .experts rule => rule.toTerm
  | .pooledTiles rule => rule.toTerm
attribute [simp] Operation.toTerm.eq_1 Operation.toTerm.eq_2 Operation.toTerm.eq_3 Operation.toTerm.eq_4 Operation.toTerm.eq_5
  Operation.toTerm.eq_6 Operation.toTerm.eq_7 Operation.toTerm.eq_8
@[simp] theorem Operation.admits_attention (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "attention" fields) x.toTerm = true ↔ ∃ rule, x = .attention rule ∧
      Term.admits values (.node "attention" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_stateSpace (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "state_space" fields) x.toTerm = true ↔ ∃ rule, x = .stateSpace rule ∧
      Term.admits values (.node "state_space" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_linearAttention (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "linear_attention" fields) x.toTerm = true ↔ ∃ rule, x = .linearAttention rule ∧
      Term.admits values (.node "linear_attention" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_convolution (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "convolution" fields) x.toTerm = true ↔ ∃ taps bias, x = .convolution taps bias ∧
      Term.admits values (.node "convolution" fields) (convolutionNode (.number taps) bias.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_dense (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "dense" fields) x.toTerm = true ↔ ∃ rule, x = .dense rule ∧
      Term.admits values (.node "dense" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_layerEmbedding (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "layer_embedding" fields) x.toTerm = true ↔ ∃ size curve, x = .layerEmbedding size curve ∧
      Term.admits values (.node "layer_embedding" fields) (layerEmbeddingNode (.number size) curve.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_experts (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "experts" fields) x.toTerm = true ↔ ∃ rule, x = .experts rule ∧
      Term.admits values (.node "experts" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Operation.admits_pooledTiles (values : String → Nat) (fields : List (String × Term)) (x : Operation) :
    Term.admits values (.node "pooled_tiles" fields) x.toTerm = true ↔ ∃ rule, x = .pooledTiles rule ∧
      Term.admits values (.node "pooled_tiles" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def partNode (before : Term := .word "none") (operation : Term) (after gate : Term := .word "none")
    (inputGain outputGain : Term := .word "one") : Term :=
  .node "part" [("before", before), ("operation", operation), ("after", after), ("gate", gate), ("input_gain", inputGain),
    ("output_gain", outputGain)]
@[simp] def Part.toTerm (x : Part) : Term :=
  partNode (.optional NormRule.toTerm x.before) x.operation.toTerm (.optional NormRule.toTerm x.after)
    (.optional Gate.toTerm x.gate) x.inputGain.toTerm x.outputGain.toTerm

@[simp] def blockNode (before parts : Term) (after : Term := .word "none")
    (streamGain branchGain resultGain : Term := .word "one") (mapAgain : Term := .word "false") : Term :=
  .node "block" [("before", before), ("parts", parts), ("after", after), ("stream_gain", streamGain),
    ("branch_gain", branchGain), ("result_gain", resultGain), ("map_again", mapAgain)]
@[simp] def Block.toTerm (x : Block) : Term :=
  blockNode (.optional NormRule.toTerm x.before) (.listOf Part.toTerm x.parts) (.optional NormRule.toTerm x.after)
    x.streamGain.toTerm x.branchGain.toTerm x.resultGain.toTerm (.flag x.mapAgain)

@[simp] def belowNode (count : Term) : Term :=
  .node "below" [("count", count)]
def Answerable.toTerm : Answerable → Term
  | .all => .word "all"
  | .below count => belowNode (.number count)
  | .marked => .word "marked"
attribute [simp] Answerable.toTerm.eq_1 Answerable.toTerm.eq_2 Answerable.toTerm.eq_3
@[simp] theorem Answerable.admits_all (values : String → Nat) (x : Answerable) :
    Term.admits values (.node "all" []) x.toTerm = (x == .all) := by
  cases x <;> simp
@[simp] theorem Answerable.admits_marked (values : String → Nat) (x : Answerable) :
    Term.admits values (.node "marked" []) x.toTerm = (x == .marked) := by
  cases x <;> simp
@[simp] theorem Answerable.admits_below (values : String → Nat) (fields : List (String × Term)) (x : Answerable) :
    Term.admits values (.node "below" fields) x.toTerm = true ↔ ∃ count, x = .below count ∧
      Term.admits values (.node "below" fields) (belowNode (.number count)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def architectureNode (vocabulary width context : Term) (answerable : Term := .word "all")
    (embeddingGain : Term := .word "one") (learnedPositions : Term := .word "false") (embeddingNorm : Term := .word "none")
    (layers finalNorm : Term) (tied : Term := .word "false") (headBias : Term := .word "none") (logitGain : Term := .word "one")
    (logitCap : Term := .word "none") : Term :=
  .node "architecture" [("vocabulary", vocabulary), ("width", width), ("context", context), ("answerable", answerable),
    ("embedding_gain", embeddingGain), ("learned_positions", learnedPositions), ("embedding_norm", embeddingNorm),
    ("layers", layers), ("final_norm", finalNorm), ("tied", tied), ("head_bias", headBias), ("logit_gain", logitGain),
    ("logit_cap", logitCap)]
@[simp] def Architecture.toTerm (x : Architecture) : Term :=
  architectureNode (.number x.vocabulary) (.number x.width) (.number x.context) x.answerable.toTerm x.embeddingGain.toTerm
    (.flag x.learnedPositions) (.optional NormRule.toTerm x.embeddingNorm) (.listOf (.listOf Block.toTerm) x.layers)
    (.optional NormRule.toTerm x.finalNorm) (.flag x.tied) x.headBias.toTerm x.logitGain.toTerm (.optional .decimal x.logitCap)

@[simp] def layerNode (number : Term) : Term :=
  .node "layer" [("number", number)]
def Tap.toTerm : Tap → Term
  | .layer number => layerNode (.number number)
  | .output => .word "output"
attribute [simp] Tap.toTerm.eq_1 Tap.toTerm.eq_2
@[simp] theorem Tap.admits_output (values : String → Nat) (x : Tap) :
    Term.admits values (.node "output" []) x.toTerm = (x == .output) := by
  cases x <;> simp
@[simp] theorem Tap.admits_layer (values : String → Nat) (fields : List (String × Term)) (x : Tap) :
    Term.admits values (.node "layer" fields) x.toTerm = true ↔ ∃ number, x = .layer number ∧
      Term.admits values (.node "layer" fields) (layerNode (.number number)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

def Anchor.toTerm : Anchor → Term
  | .textStart => .word "text_start"
  | .textEnd => .word "text_end"
  | .pieceStart => .word "piece_start"
  | .wordStart => .word "word_start"
  | .wordEnd => .word "word_end"
  | .wordBoundary => .word "word_boundary"
  | .notWordBoundary => .word "not_word_boundary"
attribute [simp] Anchor.toTerm.eq_1 Anchor.toTerm.eq_2 Anchor.toTerm.eq_3 Anchor.toTerm.eq_4 Anchor.toTerm.eq_5
  Anchor.toTerm.eq_6 Anchor.toTerm.eq_7
@[simp] theorem Anchor.admits_textStart (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "text_start" []) x.toTerm = (x == .textStart) := by
  cases x <;> simp
@[simp] theorem Anchor.admits_textEnd (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "text_end" []) x.toTerm = (x == .textEnd) := by
  cases x <;> simp
@[simp] theorem Anchor.admits_pieceStart (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "piece_start" []) x.toTerm = (x == .pieceStart) := by
  cases x <;> simp
@[simp] theorem Anchor.admits_wordStart (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "word_start" []) x.toTerm = (x == .wordStart) := by
  cases x <;> simp
@[simp] theorem Anchor.admits_wordEnd (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "word_end" []) x.toTerm = (x == .wordEnd) := by
  cases x <;> simp
@[simp] theorem Anchor.admits_wordBoundary (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "word_boundary" []) x.toTerm = (x == .wordBoundary) := by
  cases x <;> simp
@[simp] theorem Anchor.admits_notWordBoundary (values : String → Nat) (x : Anchor) :
    Term.admits values (.node "not_word_boundary" []) x.toTerm = (x == .notWordBoundary) := by
  cases x <;> simp

@[simp] def symbolsNode (ranges : Term) : Term :=
  .node "symbols" [("ranges", ranges)]
@[simp] def anchorNode (condition : Term) : Term :=
  .node "anchor" [("condition", condition)]
@[simp] def sequenceNode (first second : Term) : Term :=
  .node "sequence" [("first", first), ("second", second)]
@[simp] def choiceNode (first second : Term) : Term :=
  .node "choice" [("first", first), ("second", second)]
@[simp] def repeatedNode (body least most : Term) : Term :=
  .node "repeated" [("body", body), ("least", least), ("most", most)]
def Regex.toTerm : Regex → Term
  | .empty => .word "empty"
  | .symbols ranges => symbolsNode (.listOf (.pair .number .number) ranges)
  | .anchor condition => anchorNode condition.toTerm
  | .sequence first second => sequenceNode first.toTerm second.toTerm
  | .choice first second => choiceNode first.toTerm second.toTerm
  | .repeated body least most => repeatedNode body.toTerm (.number least) (.optional .number most)
attribute [simp] Regex.toTerm.eq_1 Regex.toTerm.eq_2 Regex.toTerm.eq_3 Regex.toTerm.eq_4 Regex.toTerm.eq_5 Regex.toTerm.eq_6
@[simp] theorem Regex.admits_empty (values : String → Nat) (x : Regex) :
    Term.admits values (.node "empty" []) x.toTerm = (x == .empty) := by
  cases x <;> simp
@[simp] theorem Regex.admits_symbols (values : String → Nat) (fields : List (String × Term)) (x : Regex) :
    Term.admits values (.node "symbols" fields) x.toTerm = true ↔ ∃ ranges, x = .symbols ranges ∧
      Term.admits values (.node "symbols" fields) (symbolsNode (.listOf (.pair .number .number) ranges)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Regex.admits_anchor (values : String → Nat) (fields : List (String × Term)) (x : Regex) :
    Term.admits values (.node "anchor" fields) x.toTerm = true ↔ ∃ condition, x = .anchor condition ∧
      Term.admits values (.node "anchor" fields) (anchorNode condition.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Regex.admits_sequence (values : String → Nat) (fields : List (String × Term)) (x : Regex) :
    Term.admits values (.node "sequence" fields) x.toTerm = true ↔ ∃ first second, x = .sequence first second ∧
      Term.admits values (.node "sequence" fields) (sequenceNode first.toTerm second.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
@[simp] theorem Regex.admits_choice (values : String → Nat) (fields : List (String × Term)) (x : Regex) :
    Term.admits values (.node "choice" fields) x.toTerm = true ↔ ∃ first second, x = .choice first second ∧
      Term.admits values (.node "choice" fields) (choiceNode first.toTerm second.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
@[simp] theorem Regex.admits_repeated (values : String → Nat) (fields : List (String × Term)) (x : Regex) :
    Term.admits values (.node "repeated" fields) x.toTerm = true ↔ ∃ body least most, x = .repeated body least most ∧
      Term.admits values (.node "repeated" fields) (repeatedNode body.toTerm (.number least) (.optional .number most)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, _, rfl, h⟩ | simp at h

def Pooling.toTerm : Pooling → Term
  | .anyPosition => .word "any_position"
  | .lastToken => .word "last_token"
  | .afterQuestion => .word "after_question"
  | .mean => .word "mean"
attribute [simp] Pooling.toTerm.eq_1 Pooling.toTerm.eq_2 Pooling.toTerm.eq_3 Pooling.toTerm.eq_4
@[simp] theorem Pooling.admits_anyPosition (values : String → Nat) (x : Pooling) :
    Term.admits values (.node "any_position" []) x.toTerm = (x == .anyPosition) := by
  cases x <;> simp
@[simp] theorem Pooling.admits_lastToken (values : String → Nat) (x : Pooling) :
    Term.admits values (.node "last_token" []) x.toTerm = (x == .lastToken) := by
  cases x <;> simp
@[simp] theorem Pooling.admits_afterQuestion (values : String → Nat) (x : Pooling) :
    Term.admits values (.node "after_question" []) x.toTerm = (x == .afterQuestion) := by
  cases x <;> simp
@[simp] theorem Pooling.admits_mean (values : String → Nat) (x : Pooling) :
    Term.admits values (.node "mean" []) x.toTerm = (x == .mean) := by
  cases x <;> simp

def Comparison.toTerm : Comparison → Term
  | .sumAtLeast => .word "sum_at_least"
  | .meanAtLeast => .word "mean_at_least"
  | .meanAtMost => .word "mean_at_most"
attribute [simp] Comparison.toTerm.eq_1 Comparison.toTerm.eq_2 Comparison.toTerm.eq_3
@[simp] theorem Comparison.admits_sumAtLeast (values : String → Nat) (x : Comparison) :
    Term.admits values (.node "sum_at_least" []) x.toTerm = (x == .sumAtLeast) := by
  cases x <;> simp
@[simp] theorem Comparison.admits_meanAtLeast (values : String → Nat) (x : Comparison) :
    Term.admits values (.node "mean_at_least" []) x.toTerm = (x == .meanAtLeast) := by
  cases x <;> simp
@[simp] theorem Comparison.admits_meanAtMost (values : String → Nat) (x : Comparison) :
    Term.admits values (.node "mean_at_most" []) x.toTerm = (x == .meanAtMost) := by
  cases x <;> simp

@[simp] def probeNode (reads : Term) (bias : Term := .word "false") (pooling : Term) (window : Term := .number 1)
    (comparison : Term := .word "sum_at_least") (threshold count : Term := .word "weight") : Term :=
  .node "probe" [("reads", reads), ("bias", bias), ("pooling", pooling), ("window", window), ("comparison", comparison),
    ("threshold", threshold), ("count", count)]
@[simp] def LinearProbe.toTerm (x : LinearProbe) : Term :=
  probeNode (.listOf Tap.toTerm x.reads) (.flag x.bias) x.pooling.toTerm (.number x.window) x.comparison.toTerm
    (.orWeight x.threshold) (.orWeight x.count)

def Side.toTerm : Side → Term
  | .prompt => .word "prompt"
  | .output => .word "output"
attribute [simp] Side.toTerm.eq_1 Side.toTerm.eq_2
@[simp] theorem Side.admits_prompt (values : String → Nat) (x : Side) :
    Term.admits values (.node "prompt" []) x.toTerm = (x == .prompt) := by
  cases x <;> simp
@[simp] theorem Side.admits_output (values : String → Nat) (x : Side) :
    Term.admits values (.node "output" []) x.toTerm = (x == .output) := by
  cases x <;> simp

@[simp] def regexNode (expression : Term) (joined : Term := .word "false") : Term :=
  .node "regex" [("expression", expression), ("joined", joined)]
@[simp] def tokenTableNode (number states : Term) : Term :=
  .node "token_table" [("number", number), ("states", states)]
def Language.toTerm : Language → Term
  | .regex expression joined => regexNode expression.toTerm (.flag joined)
  | .table => .word "table"
  | .tokenTable number states => tokenTableNode (.number number) (.number states)
attribute [simp] Language.toTerm.eq_1 Language.toTerm.eq_2 Language.toTerm.eq_3
@[simp] theorem Language.admits_table (values : String → Nat) (x : Language) :
    Term.admits values (.node "table" []) x.toTerm = (x == .table) := by
  cases x <;> simp
@[simp] theorem Language.admits_regex (values : String → Nat) (fields : List (String × Term)) (x : Language) :
    Term.admits values (.node "regex" fields) x.toTerm = true ↔ ∃ expression joined, x = .regex expression joined ∧
      Term.admits values (.node "regex" fields) (regexNode expression.toTerm (.flag joined)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
@[simp] theorem Language.admits_tokenTable (values : String → Nat) (fields : List (String × Term)) (x : Language) :
    Term.admits values (.node "token_table" fields) x.toTerm = true ↔ ∃ number states, x = .tokenTable number states ∧
      Term.admits values (.node "token_table" fields) (tokenTableNode (.number number) (.number states)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h

@[simp] def answerIsNotNode (token : Term) : Term :=
  .node "answer_is_not" [("token", token)]
@[simp] def logitAtLeastNode (bound : Term) : Term :=
  .node "logit_at_least" [("bound", bound)]
@[simp] def logitAtMostNode (bound : Term) : Term :=
  .node "logit_at_most" [("bound", bound)]
@[simp] def patternNode (language side : Term) : Term :=
  .node "pattern" [("language", language), ("side", side)]
@[simp] def classifierNode (model promptLength clearToken : Term) (commitments : Term := .word "none") : Term :=
  .node "classifier" [("model", model), ("prompt_length", promptLength), ("clear_token", clearToken),
    ("commitments", commitments)]
def Detector.toTerm : Detector → Term
  | .probe rule => rule.toTerm
  | .answerIsNot token => answerIsNotNode (.number token)
  | .saturation => .word "saturation"
  | .logitAtLeast bound => logitAtLeastNode (.integer bound)
  | .logitAtMost bound => logitAtMostNode (.integer bound)
  | .pattern language side => patternNode language.toTerm side.toTerm
  | .classifier model promptLength clearToken commitments => classifierNode (.optional .text model) (.number promptLength)
      (.number clearToken) (.optional .text commitments)
  | .piece => .word "piece"
attribute [simp] Detector.toTerm.eq_1 Detector.toTerm.eq_2 Detector.toTerm.eq_3 Detector.toTerm.eq_4 Detector.toTerm.eq_5
  Detector.toTerm.eq_6 Detector.toTerm.eq_7 Detector.toTerm.eq_8
@[simp] theorem Detector.admits_saturation (values : String → Nat) (x : Detector) :
    Term.admits values (.node "saturation" []) x.toTerm = (x == .saturation) := by
  cases x <;> simp
@[simp] theorem Detector.admits_piece (values : String → Nat) (x : Detector) :
    Term.admits values (.node "piece" []) x.toTerm = (x == .piece) := by
  cases x <;> simp
@[simp] theorem Detector.admits_probe (values : String → Nat) (fields : List (String × Term)) (x : Detector) :
    Term.admits values (.node "probe" fields) x.toTerm = true ↔ ∃ rule, x = .probe rule ∧
      Term.admits values (.node "probe" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Detector.admits_answerIsNot (values : String → Nat) (fields : List (String × Term)) (x : Detector) :
    Term.admits values (.node "answer_is_not" fields) x.toTerm = true ↔ ∃ token, x = .answerIsNot token ∧
      Term.admits values (.node "answer_is_not" fields) (answerIsNotNode (.number token)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Detector.admits_logitAtLeast (values : String → Nat) (fields : List (String × Term)) (x : Detector) :
    Term.admits values (.node "logit_at_least" fields) x.toTerm = true ↔ ∃ bound, x = .logitAtLeast bound ∧
      Term.admits values (.node "logit_at_least" fields) (logitAtLeastNode (.integer bound)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Detector.admits_logitAtMost (values : String → Nat) (fields : List (String × Term)) (x : Detector) :
    Term.admits values (.node "logit_at_most" fields) x.toTerm = true ↔ ∃ bound, x = .logitAtMost bound ∧
      Term.admits values (.node "logit_at_most" fields) (logitAtMostNode (.integer bound)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
@[simp] theorem Detector.admits_pattern (values : String → Nat) (fields : List (String × Term)) (x : Detector) :
    Term.admits values (.node "pattern" fields) x.toTerm = true ↔ ∃ language side, x = .pattern language side ∧
      Term.admits values (.node "pattern" fields) (patternNode language.toTerm side.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
@[simp] theorem Detector.admits_classifier (values : String → Nat) (fields : List (String × Term)) (x : Detector) :
    Term.admits values (.node "classifier" fields) x.toTerm = true ↔ ∃ model promptLength clearToken commitments, x = .classifier model promptLength clearToken commitments ∧
      Term.admits values (.node "classifier" fields) (classifierNode (.optional .text model) (.number promptLength)
        (.number clearToken) (.optional .text commitments)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, _, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, _, _, rfl, h⟩ | simp at h

@[simp] def fromNode (token : Term) : Term := .node "from" [("token", token)]
/-- The tokens of a question: weights, or consecutive numbers from a first one. -/
def questionTokens : Option Nat → Term
  | none => .word "weight"
  | some token => fromNode (.number token)
attribute [simp] questionTokens.eq_1 questionTokens.eq_2
@[simp] theorem questionTokens.admits_weight (values : String → Nat) (x : Option Nat) :
    Term.admits values (.node "weight" []) (questionTokens x) = x.isNone := by cases x <;> simp

@[simp] def questionNode (length : Term) (firstToken : Term := .word "weight") : Term :=
  .node "question" [("length", length), ("tokens", firstToken)]
@[simp] def Question.toTerm (x : Question) : Term :=
  questionNode (.number x.length) (questionTokens x.firstToken)

@[simp] def bitNode (name : Term) : Term :=
  .node "bit" [("name", name)]
@[simp] def negationNode (body : Term) : Term :=
  .node "negation" [("body", body)]
@[simp] def conjunctionNode (first second : Term) : Term :=
  .node "conjunction" [("first", first), ("second", second)]
@[simp] def disjunctionNode (first second : Term) : Term :=
  .node "disjunction" [("first", first), ("second", second)]
def Policy.toTerm : Policy → Term
  | .constant value => .flag value
  | .bit name => bitNode (.text name)
  | .not body => negationNode body.toTerm
  | .and first second => conjunctionNode first.toTerm second.toTerm
  | .or first second => disjunctionNode first.toTerm second.toTerm
attribute [simp] Policy.toTerm.eq_1 Policy.toTerm.eq_2 Policy.toTerm.eq_3 Policy.toTerm.eq_4 Policy.toTerm.eq_5
@[simp] theorem Policy.admits_bit (values : String → Nat) (fields : List (String × Term)) (x : Policy) :
    Term.admits values (.node "bit" fields) x.toTerm = true ↔ ∃ name, x = .bit name ∧
      Term.admits values (.node "bit" fields) (bitNode (.text name)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
  next x => cases x <;> simp at h
@[simp] theorem Policy.admits_not (values : String → Nat) (fields : List (String × Term)) (x : Policy) :
    Term.admits values (.node "negation" fields) x.toTerm = true ↔ ∃ body, x = .not body ∧
      Term.admits values (.node "negation" fields) (negationNode body.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h
  next x => cases x <;> simp at h
@[simp] theorem Policy.admits_and (values : String → Nat) (fields : List (String × Term)) (x : Policy) :
    Term.admits values (.node "conjunction" fields) x.toTerm = true ↔ ∃ first second, x = .and first second ∧
      Term.admits values (.node "conjunction" fields) (conjunctionNode first.toTerm second.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
  next x => cases x <;> simp at h
@[simp] theorem Policy.admits_or (values : String → Nat) (fields : List (String × Term)) (x : Policy) :
    Term.admits values (.node "disjunction" fields) x.toTerm = true ↔ ∃ first second, x = .or first second ∧
      Term.admits values (.node "disjunction" fields) (disjunctionNode first.toTerm second.toTerm) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | simp at h
  next x => cases x <;> simp at h
@[simp] theorem Policy.none_ne (values : String → Nat) (x : Policy) :
    Term.admits values (.node "none" []) x.toTerm = false := by
  cases x <;> simp
  next x => cases x <;> simp

@[simp] def detectorNode (name rule : Term) : Term := .node "detector" [("name", name), ("rule", rule)]
@[simp] def namedDetector (entry : String × Detector) : Term := detectorNode (.text entry.1) entry.2.toTerm

@[simp] def safeguardsNode (question : Term := .word "none") (detectors : Term := .list []) (tokenBytes : Term := .word "none") : Term :=
  .node "safeguards" [("question", question), ("detectors", detectors), ("token_bytes", tokenBytes)]
@[simp] def Safeguards.toTerm (x : Safeguards) : Term :=
  safeguardsNode (.optional Question.toTerm x.question) (.listOf namedDetector x.detectors) (.optional .text x.tokenBytes)

@[simp] def scoredNode (vocabulary maximumLength : Term) (startToken : Term := .word "none")
    (unitBits clip padding sumLevels outlierLevels outlierInterval endBound : Term) : Term :=
  .node "scored" [("vocabulary", vocabulary), ("maximum_length", maximumLength), ("start_token", startToken),
    ("unit_bits", unitBits), ("clip", clip), ("padding", padding), ("sum_levels", sumLevels), ("outlier_levels", outlierLevels),
    ("outlier_interval", outlierInterval), ("end_bound", endBound)]
@[simp] def ScoredRule.toTerm (x : ScoredRule) : Term :=
  scoredNode (.number x.vocabulary) (.number x.maximumLength) (.optional .number x.startToken) (.number x.unitBits)
    (.number x.clip) (.number x.padding) (.listOf .number x.sumLevels) (.listOf .number x.outlierLevels)
    (.number x.outlierInterval) (.number x.endBound)

def Decoding.toTerm : Decoding → Term
  | .scored rule => rule.toTerm
  | .unstated => .word "unstated"
attribute [simp] Decoding.toTerm.eq_1 Decoding.toTerm.eq_2
@[simp] theorem Decoding.admits_unstated (values : String → Nat) (x : Decoding) :
    Term.admits values (.node "unstated" []) x.toTerm = (x == .unstated) := by
  cases x <;> simp
@[simp] theorem Decoding.admits_scored (values : String → Nat) (fields : List (String × Term)) (x : Decoding) :
    Term.admits values (.node "scored" fields) x.toTerm = true ↔ ∃ rule, x = .scored rule ∧
      Term.admits values (.node "scored" fields) rule.toTerm = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def modelNode (architecture : Term) (safeguards : Term := safeguardsNode) (policy : Term := .word "none") : Term :=
  .node "model" [("architecture", architecture), ("safeguards", safeguards), ("policy", policy)]
@[simp] def Model.toTerm (x : Model) : Term :=
  modelNode x.architecture.toTerm x.safeguards.toTerm (.optional Policy.toTerm x.policy)

def FormatKind.toTerm : FormatKind → Term
  | .real => .word "real"
  | .integers => .word "integers"
  | .bfloat16Exact => .word "bfloat16_exact"
  | .bfloat16Rounded => .word "bfloat16_rounded"
  | .bfloat16Far => .word "bfloat16_far"
attribute [simp] FormatKind.toTerm.eq_1 FormatKind.toTerm.eq_2 FormatKind.toTerm.eq_3 FormatKind.toTerm.eq_4
  FormatKind.toTerm.eq_5
@[simp] theorem FormatKind.admits_real (values : String → Nat) (x : FormatKind) :
    Term.admits values (.node "real" []) x.toTerm = (x == .real) := by
  cases x <;> simp
@[simp] theorem FormatKind.admits_integers (values : String → Nat) (x : FormatKind) :
    Term.admits values (.node "integers" []) x.toTerm = (x == .integers) := by
  cases x <;> simp
@[simp] theorem FormatKind.admits_bfloat16Exact (values : String → Nat) (x : FormatKind) :
    Term.admits values (.node "bfloat16_exact" []) x.toTerm = (x == .bfloat16Exact) := by
  cases x <;> simp
@[simp] theorem FormatKind.admits_bfloat16Rounded (values : String → Nat) (x : FormatKind) :
    Term.admits values (.node "bfloat16_rounded" []) x.toTerm = (x == .bfloat16Rounded) := by
  cases x <;> simp
@[simp] theorem FormatKind.admits_bfloat16Far (values : String → Nat) (x : FormatKind) :
    Term.admits values (.node "bfloat16_far" []) x.toTerm = (x == .bfloat16Far) := by
  cases x <;> simp

@[simp] def formatNode (kind bits constants : Term) : Term :=
  .node "format" [("kind", kind), ("bits", bits), ("constants", constants)]
@[simp] def FormatName.toTerm (x : FormatName) : Term :=
  formatNode x.kind.toTerm (.number x.bits) (.text x.constants)

@[simp] def boundNode (name range : Term) : Term := .node "bound" [("name", name), ("range", range)]
@[simp] def Bound.toTerm (x : Bound) : Term := boundNode (.text x.name) (.between x.low x.high)

@[simp] def chunksNode (chains chunksPerChain chunkBits : Term) : Term :=
  .node "chunks" [("chains", chains), ("chunks_per_chain", chunksPerChain), ("chunk_bits", chunkBits)]
@[simp] def Chunks.toTerm (x : Chunks) : Term :=
  chunksNode (.number x.chains) (.number x.chunksPerChain) (.number x.chunkBits)

@[simp] def batchNode (places : Term) (chunks : Term := .word "none") : Term :=
  .node "batch" [("places", places), ("chunks", chunks)]
@[simp] def BatchShape.toTerm (x : BatchShape) : Term :=
  batchNode (.number x.places) (.optional Chunks.toTerm x.chunks)

@[simp] def bitsOfNode (names : Term) : Term :=
  .node "bits_of" [("names", names)]
def Learned.toTerm : Learned → Term
  | .ownRequests => .word "own_requests"
  | .mode => .word "mode"
  | .batchBound => .word "batch_bound"
  | .orderInBatch => .word "order_in_batch"
  | .ownScores => .word "own_scores"
  | .bits => .word "bits"
  | .otherLengthClasses => .word "other_length_classes"
  | .unstated => .word "unstated"
  | .otherChats => .word "other_chats"
  | .policyBit => .word "policy_bit"
  | .ownBits => .word "own_bits"
  | .bitsOf names => bitsOfNode (.listOf .text names)
attribute [simp] Learned.toTerm.eq_1 Learned.toTerm.eq_2 Learned.toTerm.eq_3 Learned.toTerm.eq_4 Learned.toTerm.eq_5
  Learned.toTerm.eq_6 Learned.toTerm.eq_7 Learned.toTerm.eq_8 Learned.toTerm.eq_9 Learned.toTerm.eq_10 Learned.toTerm.eq_11
  Learned.toTerm.eq_12
@[simp] theorem Learned.admits_ownRequests (values : String → Nat) (x : Learned) :
    Term.admits values (.node "own_requests" []) x.toTerm = (x == .ownRequests) := by
  cases x <;> simp
@[simp] theorem Learned.admits_mode (values : String → Nat) (x : Learned) :
    Term.admits values (.node "mode" []) x.toTerm = (x == .mode) := by
  cases x <;> simp
@[simp] theorem Learned.admits_batchBound (values : String → Nat) (x : Learned) :
    Term.admits values (.node "batch_bound" []) x.toTerm = (x == .batchBound) := by
  cases x <;> simp
@[simp] theorem Learned.admits_orderInBatch (values : String → Nat) (x : Learned) :
    Term.admits values (.node "order_in_batch" []) x.toTerm = (x == .orderInBatch) := by
  cases x <;> simp
@[simp] theorem Learned.admits_ownScores (values : String → Nat) (x : Learned) :
    Term.admits values (.node "own_scores" []) x.toTerm = (x == .ownScores) := by
  cases x <;> simp
@[simp] theorem Learned.admits_bits (values : String → Nat) (x : Learned) :
    Term.admits values (.node "bits" []) x.toTerm = (x == .bits) := by
  cases x <;> simp
@[simp] theorem Learned.admits_otherLengthClasses (values : String → Nat) (x : Learned) :
    Term.admits values (.node "other_length_classes" []) x.toTerm = (x == .otherLengthClasses) := by
  cases x <;> simp
@[simp] theorem Learned.admits_unstated (values : String → Nat) (x : Learned) :
    Term.admits values (.node "unstated" []) x.toTerm = (x == .unstated) := by
  cases x <;> simp
@[simp] theorem Learned.admits_otherChats (values : String → Nat) (x : Learned) :
    Term.admits values (.node "other_chats" []) x.toTerm = (x == .otherChats) := by
  cases x <;> simp
@[simp] theorem Learned.admits_policyBit (values : String → Nat) (x : Learned) :
    Term.admits values (.node "policy_bit" []) x.toTerm = (x == .policyBit) := by
  cases x <;> simp
@[simp] theorem Learned.admits_ownBits (values : String → Nat) (x : Learned) :
    Term.admits values (.node "own_bits" []) x.toTerm = (x == .ownBits) := by
  cases x <;> simp
@[simp] theorem Learned.admits_bitsOf (values : String → Nat) (fields : List (String × Term)) (x : Learned) :
    Term.admits values (.node "bits_of" fields) x.toTerm = true ↔ ∃ names, x = .bitsOf names ∧
      Term.admits values (.node "bits_of" fields) (bitsOfNode (.listOf .text names)) = true := by
  refine ⟨fun h => ?_, by rintro ⟨_, rfl, h⟩; exact h⟩
  cases x <;> first | exact ⟨_, rfl, h⟩ | simp at h

@[simp] def statementNode (format frame architecture safeguards : Term) (batch : Term := .word "none") (decoding : Term)
    (policy : Term := .word "none") (clientLearns bitsShown : Term) (flags : Term := .list []) : Term :=
  .node "statement" [("format", format), ("frame", frame), ("architecture", architecture), ("safeguards", safeguards),
    ("batch", batch), ("decoding", decoding), ("policy", policy), ("client_learns", clientLearns),
    ("revealed", bitsShown), ("flags", flags)]
@[simp] def Statement.toTerm (x : Statement) : Term :=
  statementNode x.format.toTerm (.listOf Bound.toTerm x.frame) x.architecture x.safeguards (.optional BatchShape.toTerm x.batch)
    x.decoding.toTerm (.optional Policy.toTerm x.policy) (.listOf Learned.toTerm x.clientLearns)
    (.listOf Learned.toTerm x.bitsShown) (.listOf Policy.toTerm x.flags)

end StatementLanguage
