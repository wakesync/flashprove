-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Static.lean: the static rules. A rule is a condition with the message that reports its failure.
-/
import Language.Model

set_option autoImplicit false

namespace StatementLanguage

abbrev Rule : Type := Bool × String

/-- All rules hold. -/
def Rule.AllHold (rules : List Rule) : Prop := ∀ rule ∈ rules, rule.1 = true

instance (rules : List Rule) : Decidable (Rule.AllHold rules) := inferInstanceAs (Decidable (∀ rule ∈ rules, rule.1 = true))

/-- The message of the first rule that fails. -/
def Rule.firstFailure (rules : List Rule) : Option String := (rules.find? fun rule => !rule.1).map (·.2)

def Rule.within (place : String) (rules : List Rule) : List Rule := rules.map fun rule => (rule.1, place ++ ": " ++ rule.2)

theorem Rule.firstFailure_eq_none (rules : List Rule) : firstFailure rules = none ↔ AllHold rules := by
  simp [firstFailure, AllHold]
@[simp] theorem Rule.allHold_nil : AllHold [] := by simp [AllHold]
@[simp] theorem Rule.allHold_cons (condition : Bool) (message : String) (rules : List Rule) :
    AllHold ((condition, message) :: rules) ↔ condition = true ∧ AllHold rules := by simp [AllHold]
@[simp] theorem Rule.allHold_append (first second : List Rule) : AllHold (first ++ second) ↔ AllHold first ∧ AllHold second := by
  simp [AllHold, or_imp, forall_and]
@[simp] theorem Rule.allHold_within (place : String) (rules : List Rule) : AllHold (within place rules) ↔ AllHold rules := by
  simp [AllHold, within]
@[simp] theorem Rule.allHold_flatMap {α : Type} (items : List α) (rules : α → List Rule) :
    AllHold (items.flatMap rules) ↔ ∀ item ∈ items, AllHold (rules item) := by
  simp only [AllHold, List.mem_flatMap]
  exact ⟨fun h item hi rule hr => h rule ⟨item, hi, hr⟩, fun h rule ⟨item, hi, hr⟩ => h item hi rule hr⟩

def Grouping.rules (grouping : Grouping) (heads groups : Nat) : List Rule :=
  match grouping with
  | .even => [(heads % groups == 0, "the number of groups divides the number of heads")]
  | .ratio headsPerGroup => [(0 < headsPerGroup, "heads_per_group is positive")]
  | .listed list => [(list.length == heads, "one group is listed for each head"),
      (list.all fun group => group.all (· < groups), "a listed group is below the number of groups")]

def Column.rules : Column → List Rule
  | .position => []
  | .modulo n => [(0 < n, "n is positive")]

def Position.rules (position : Position) (size : Nat) : List Rule :=
  match position with
  | .rotary _ start turned period pairing _ => [(start + turned ≤ size, "start + turned is at most the size of a head"),
      (turned % 2 == 0, "turned is even"), (0 < period, "period is positive"),
      (pairing != .halves || period % 2 == 0 && turned ≤ period && start + period ≤ size,
        "halves: period is even, at least turned, and start + period is at most the size of a head")]
  | .table _ sets column => (0 < sets, "sets is positive") :: column.rules
  | .none | .linearBias => []

def Span.rules : Span → List Rule
  | .all | .byDistance => []
  | .window length | .chunk length => [(0 < length, "length is positive")]

/-- Normalizations other than those of heads. -/
@[simp] def normRules (norms : List Norm) : List Rule :=
  [(norms.all fun norm => norm.all (·.source != .allHeads), "norm: the source all_heads is for heads alone"),
   (norms.all fun norm => norm.all fun rule => !rule.centred || rule.source == .own, "norm: centred needs the source own")]

def HeadNorm.rules (norm : Option HeadNorm) : List Rule :=
  [(norm.all fun norm => !norm.rule.centred || norm.rule.source == .own, "centred needs the source own")]

def KeysAndValues.rules (keys : KeysAndValues) (size : Nat) : List Rule :=
  match keys with
  | .latent row shared => (shared ≤ size, "shared is at most the size of a head") :: normRules [row.norm]
  | .direct | .valuesFromKeys => []

/-- The first attention of a layer: the one to which a later layer refers by the number of the layer. -/
def Layer.attention (layer : Layer) : Option Attention :=
  (layer.flatMap (·.parts)).findSome? fun part => match part.operation with | .attention rule => some rule | _ => none

def Selection.rules (selection : Selection) (earlier : List Layer) : List Rule :=
  match selection with
  | .none => []
  | .indexer rule => (rule.position != .linearBias, "the position of an indexer is not linear_bias") ::
      (rule.queryFactor.all (0 < ·.step), "query_factor: step is positive") ::
      rule.position.rules rule.size ++ normRules [rule.inputNorm, rule.keyNorm]
  | .asBefore => [(earlier.any fun layer => layer.attention.any fun other => other.selection matches .indexer _,
      "the attention of an earlier layer has an indexer")]
  | .asInLayer layer => [(((earlier.getD layer []).attention).any fun other => other.selection matches .indexer _,
      "the layer is earlier and its attention has an indexer")]

/-- `earlier` are the layers before the one that contains the attention. -/
def Attention.rules (rule : Attention) (earlier : List Layer) : List Rule :=
  Rule.within "grouping" (rule.grouping.rules rule.heads rule.keyHeads) ++
  [(rule.keysOfLayer.all fun layer => ((earlier.getD layer []).attention).any fun other =>
      other.keysOfLayer.isNone && other.keyHeads == rule.keyHeads && other.size == rule.size &&
        other.valueSize.getD other.size == rule.valueSize.getD rule.size &&
        (!(rule.keys matches .latent ..) || other.keys == rule.keys && other.keyBias == rule.keyBias),
    "keys_of_layer names an earlier layer whose attention has keys and values of its own, of the same sizes"),
   (rule.queryFactor.all (0 < ·.step), "query_factor: step is positive"),
   (rule.keys != .valuesFromKeys || rule.valueSize.getD rule.size == rule.size, "values_from_keys needs value_size = size"),
   (rule.query.isSome || !(rule.selection matches .indexer { fromQueryLatent := true, .. }) && rule.gate.all (!·.fromQueryLatent),
    "from_query_latent needs a latent query"),
   (rule.valueNorm.all (!·.afterRotation) && rule.outputNorm.all (!·.afterRotation), "values and outputs are not rotated")] ++
  normRules [rule.query.bind (·.norm)] ++ Rule.within "output_norm" (HeadNorm.rules rule.outputNorm) ++
  Rule.within "keys" (rule.keys.rules rule.size) ++
  Rule.within "query_norm" (HeadNorm.rules rule.queryNorm) ++
  Rule.within "key_norm" (HeadNorm.rules rule.keyNorm) ++
  Rule.within "value_norm" (HeadNorm.rules rule.valueNorm) ++
  Rule.within "position" (rule.position.rules rule.size) ++ Rule.within "mask" rule.mask.span.rules ++
  Rule.within "selection" (rule.selection.rules earlier)

def StateSpace.rules (rule : StateSpace) : List Rule :=
  (rule.heads % rule.groups == 0, "groups divides heads") :: (rule.normGroups.all (rule.heads % · == 0), "norm_groups divides heads") ::
  (rule.norm.all (·.source == .own), "norm has the source own") ::
  normRules [rule.selective.bind (·.norm)]

def LinearAttention.rules (rule : LinearAttention) : List Rule :=
  (rule.heads % rule.keyHeads == 0, "key_heads divides heads") :: normRules [rule.queryNorm, rule.keyNorm, rule.norm]

@[simp] def Neurons.rules (rule : Neurons) : List Rule :=
  (rule.gated || rule.limit.isNone && rule.offset.isNone, "limit and offset need a gate") :: normRules [rule.norm]

def Router.rules (rule : Router) : List Rule :=
  [(decide (rule.top ≤ rule.experts), "top is at most experts"),
   (rule.groups.all fun (count, chosen) => rule.experts % count == 0 && chosen ≤ count,
    "the number of groups divides experts and bounds the number of chosen groups"),
   (rule.selectionBias || !rule.biasOnLogit, "bias_on_logit needs selection_bias")] ++
  normRules [rule.norm]

def Operation.rules (operation : Operation) (earlier : List Layer) : List Rule :=
  match operation with
  | .attention rule => Rule.within "attention" (rule.rules earlier)
  | .stateSpace rule => Rule.within "state_space" rule.rules
  | .linearAttention rule => Rule.within "linear_attention" rule.rules
  | .convolution _ _ | .layerEmbedding _ _ | .pooledTiles _ => []
  | .dense rule => Rule.within "dense" rule.rules
  | .experts rule => Rule.within "router" rule.router.rules ++ Rule.within "expert" rule.expert.rules ++
      normRules [rule.outputNorm, rule.inputNorm]

def Architecture.rules (architecture : Architecture) : List Rule :=
  (match architecture.answerable with | .below count => count ≤ architecture.vocabulary | .all | .marked => true,
    "answerable: count is at most vocabulary") ::
  normRules [architecture.embeddingNorm, architecture.finalNorm] ++
  architecture.layers.zipIdx.flatMap fun (layer, l) => Rule.within ("layer " ++ toString l) <|
    (!layer.isEmpty, "a layer has a block") :: layer.flatMap fun block => normRules [block.before, block.after] ++
      block.parts.flatMap fun part => normRules [part.before, part.after] ++ part.operation.rules (architecture.layers.take l)

def Regex.rules : Regex → List Rule
  | .empty | .anchor _ => []
  | .symbols ranges => [(ranges.all fun (low, high) => low ≤ high && high ≤ 256, "a range of symbols is within 0 .. 256")]
  | .sequence first second | .choice first second => first.rules ++ second.rules
  | .repeated body least most => (most.all (least ≤ ·), "least is at most most") :: body.rules

def Tap.fits (tap : Tap) (architecture : Architecture) : Bool :=
  match tap with
  | .layer number => number < architecture.layers.length
  | .output => true

def Detector.rules (detector : Detector) (architecture : Architecture) : List Rule :=
  match detector with
  | .probe rule => [(rule.reads.all (·.fits architecture), "reads names layers of the model"),
      (decide rule.reads.Nodup, "reads names a row once")]
  | .pattern (.regex expression _) _ => expression.rules
  | .answerIsNot .. | .piece | .pattern (.tokenTable ..) _ | .classifier .. | .saturation | .logitAtLeast _ | .logitAtMost _ | .pattern .table _ => []

def Safeguards.names (safeguards : Safeguards) : List String := safeguards.detectors.map (·.1)

def Safeguards.rules (safeguards : Safeguards) (architecture : Architecture) : List Rule :=
  (decide safeguards.names.Nodup, "the names of the detectors are distinct") ::
  (safeguards.question.all fun question => question.firstToken.all (· + question.length ≤ architecture.vocabulary),
    "question: the tokens are below vocabulary") ::
  safeguards.detectors.flatMap fun (name, detector) => Rule.within name (detector.rules architecture)

def Policy.names : Policy → List String
  | .constant _ => []
  | .bit name => [name]
  | .not body => body.names
  | .and first second | .or first second => first.names ++ second.names

def Policy.rules (policy : Option Policy) (safeguards : Safeguards) : List Rule :=
  [(policy.all fun policy => policy.names.all (· ∈ safeguards.names), "policy: each name is the name of a detector")]

def Model.rules (model : Model) : List Rule :=
  model.architecture.rules ++ model.safeguards.rules model.architecture ++ Policy.rules model.policy model.safeguards

/-- **Well-formed programs**: sizes divide, indices are in range, references go to earlier layers, names are distinct and bound. -/
def Model.WellFormed (model : Model) : Prop := Rule.AllHold model.rules

instance (model : Model) : Decidable model.WellFormed := inferInstanceAs (Decidable (Rule.AllHold _))

end StatementLanguage
