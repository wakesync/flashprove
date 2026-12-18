-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/DecodeFacts.lean: decoding inverts `toTerm`.
-/
import Language.Decode

set_option autoImplicit false

namespace StatementLanguage

namespace Term

@[simp] theorem toNumber_number (n : Nat) : toNumber (.number n) = .ok n := rfl
@[simp] theorem toDecimal_decimal (value : Decimal) : toDecimal (.decimal value) = .ok value := rfl
@[simp] theorem toText_text (value : String) : toText (.text value) = .ok value := rfl
@[simp] theorem toFlag_flag (value : Bool) : toFlag (flag value) = .ok value := by cases value <;> rfl
@[simp] theorem toInteger_integer (value : Int) : toInteger (integer value) = .ok value := by
  cases value with
  | ofNat n => rfl
  | negSucc n =>
    have := (Decimal.of_whole true (n + 1) (by omega)).2.2
    simp only [integer, toInteger, Decimal.wholePart, this]; rfl
@[simp] theorem integer_ne_none (value : Int) : integer value ≠ .node "none" [] := by cases value <;> simp [integer]
@[simp] theorem toOrWeight_orWeight (x : Option Int) : toOrWeight (orWeight x) = .ok x := by
  cases x with
  | none => rfl
  | some value =>
    have : integer value ≠ .node "weight" [] := by cases value <;> simp [integer]
    simp [toOrWeight, this, Functor.map, Except.map]
@[simp] theorem listOf_ne_none {α : Type} (f : α → Term) (items : List α) : listOf f items ≠ .node "none" [] := by simp [listOf]
@[simp] theorem pair_ne_none {α β : Type} (f : α → Term) (g : β → Term) (x : α × β) : pair f g x ≠ .node "none" [] := by simp [pair]
@[simp] theorem toOptional_optional {α : Type} (f : α → Term) (g : Term → Except String α) (inverse : ∀ x, g (f x) = .ok x)
    (present : ∀ x, f x ≠ .node "none" []) (x : Option α) : toOptional g (optional f x) = .ok x := by
  cases x <;> simp [toOptional, inverse, present, pure, Except.pure, Functor.map, Except.map]
@[simp] theorem toList_listOf {α : Type} (f : α → Term) (g : Term → Except String α) (inverse : ∀ x, g (f x) = .ok x)
    (items : List α) : toList g (listOf f items) = .ok items := by
  simp only [listOf, toList]
  induction items <;> simp [*, bind, Except.bind, pure, Except.pure]
@[simp] theorem toPair_pair {α β : Type} (f : α → Term) (g : β → Term) (f' : Term → Except String α) (g' : Term → Except String β)
    (hf : ∀ x, f' (f x) = .ok x) (hg : ∀ x, g' (g x) = .ok x) (x : α × β) : toPair f' g' (pair f g x) = .ok x := by
  simp [pair, toPair, hf, hg, bind, Except.bind, pure, Except.pure]

end Term

theorem bind_ok {α β : Type} {first : Except String α} {value : α} {next : α → Except String β} {result : Except String β}
    (h : first = .ok value) (rest : next value = result) : (first >>= next) = result := by rw [h]; exact rest

@[simp] theorem Constant.ofTerm_toTerm (x : Constant) : ofTerm x.toTerm = .ok x := by
  cases x with
  | value number => rfl
  | weight => rfl
@[simp] theorem Factor.ofTerm_toTerm (x : Factor) : ofTerm x.toTerm = .ok x := by
  cases x with
  | one => rfl
  | value number => rfl
  | root size =>
    simp only [toTerm, rootNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | inverseRoot size =>
    simp only [toTerm, inverseRootNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | scalar => rfl
  | vector => rfl
  | onePlusVector => rfl
  | sigmoid => rfl
  | sigmoidComplement => rfl
@[simp] theorem Factor.toTerm_ne_none (x : Factor) : x.toTerm ≠ .node "none" [] := fun h => by
  simpa [h] using none_ne (fun _ => 0) x
@[simp] theorem Bias.ofTerm_toTerm (x : Bias) : ofTerm x.toTerm = .ok x := by
  cases x with
  | none => rfl
  | vector => rfl
@[simp] theorem NormSource.ofTerm_toTerm (x : NormSource) : ofTerm x.toTerm = .ok x := by
  cases x with
  | own => rfl
  | allHeads => rfl
  | map => rfl
@[simp ↓] theorem NormRule.ofTerm_toTerm (x : NormRule) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, normNode, ofTerm]
  exact bind_ok (Term.toFlag_flag _) <| bind_ok (Constant.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <|
    bind_ok (Bias.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <|
    bind_ok (NormSource.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <| rfl
theorem NormRule.toTerm_ne_none (x : NormRule) : x.toTerm ≠ .node "none" [] := by simp
@[simp ↓] theorem HeadNorm.ofTerm_toTerm (x : HeadNorm) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, headNormNode, ofTerm]
  exact bind_ok (NormRule.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toFlag_flag _) <| rfl
theorem HeadNorm.toTerm_ne_none (x : HeadNorm) : x.toTerm ≠ .node "none" [] := by simp
@[simp] theorem Grouping.ofTerm_toTerm (x : Grouping) : ofTerm x.toTerm = .ok x := by
  cases x with
  | even => rfl
  | ratio headsPerGroup =>
    simp only [toTerm, ratioNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | listed groups =>
    simp only [toTerm, listedNode, ofTerm]
    exact bind_ok (Term.toList_listOf _ _ (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun)) _) <|
      rfl
@[simp] theorem Pairing.ofTerm_toTerm (x : Pairing) : ofTerm x.toTerm = .ok x := by
  cases x with
  | neighbours => rfl
  | halves => rfl
@[simp] theorem RotaryScaling.ofTerm_toTerm (x : RotaryScaling) : ofTerm x.toTerm = .ok x := by
  cases x with
  | none => rfl
  | linear factor =>
    simp only [toTerm, linearNode, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| rfl
  | llama3 factor lowFrequency highFrequency originalContext =>
    simp only [toTerm, llama3Node, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| bind_ok (Term.toDecimal_decimal _) <| bind_ok (Term.toDecimal_decimal _) <|
      bind_ok (Term.toNumber_number _) <| rfl
  | yarn factor fast slow attentionFactor originalContext truncate =>
    simp only [toTerm, yarnNode, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| bind_ok (Term.toDecimal_decimal _) <| bind_ok (Term.toDecimal_decimal _) <|
      bind_ok (Term.toDecimal_decimal _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toFlag_flag _) <| rfl
  | byPair attentionFactor =>
    simp only [toTerm, byPairNode, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| rfl
@[simp] theorem Column.ofTerm_toTerm (x : Column) : ofTerm x.toTerm = .ok x := by
  cases x with
  | position => rfl
  | modulo n =>
    simp only [toTerm, moduloNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
@[simp] theorem Position.ofTerm_toTerm (x : Position) : ofTerm x.toTerm = .ok x := by
  cases x with
  | none => rfl
  | rotary base start turned period pairing scaling =>
    simp only [toTerm, rotaryNode, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
      bind_ok (Term.toNumber_number _) <| bind_ok (Pairing.ofTerm_toTerm _) <| bind_ok (RotaryScaling.ofTerm_toTerm _) <| rfl
  | table perLayer sets column =>
    simp only [toTerm, tableNode, ofTerm]
    exact bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Column.ofTerm_toTerm _) <| rfl
  | linearBias => rfl
@[simp ↓] theorem QueryFactor.ofTerm_toTerm (x : QueryFactor) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, queryFactorNode, ofTerm]
  exact bind_ok (Constant.ofTerm_toTerm _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toFlag_flag _) <| rfl
theorem QueryFactor.toTerm_ne_none (x : QueryFactor) : x.toTerm ≠ .node "none" [] := by simp
@[simp] theorem Span.ofTerm_toTerm (x : Span) : ofTerm x.toTerm = .ok x := by
  cases x with
  | all => rfl
  | window length =>
    simp only [toTerm, windowNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | chunk length =>
    simp only [toTerm, chunkNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | byDistance => rfl
@[simp] theorem FirstSeen.ofTerm_toTerm (x : FirstSeen) : ofTerm x.toTerm = .ok x := by
  cases x with
  | bySpan => rfl
  | always => rfl
@[simp ↓] theorem Mask.ofTerm_toTerm (x : Mask) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, maskNode, ofTerm]
  exact bind_ok (Span.ofTerm_toTerm _) <| bind_ok (FirstSeen.ofTerm_toTerm _) <| rfl
@[simp ↓] theorem Latent.ofTerm_toTerm (x : Latent) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, latentNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toFlag_flag _) <| rfl
theorem Latent.toTerm_ne_none (x : Latent) : x.toTerm ≠ .node "none" [] := by simp
@[simp] theorem KeysAndValues.ofTerm_toTerm (x : KeysAndValues) : ofTerm x.toTerm = .ok x := by
  cases x with
  | direct => rfl
  | valuesFromKeys => rfl
  | latent row shared =>
    simp only [toTerm, latentKeysNode, ofTerm]
    exact bind_ok (Latent.ofTerm_toTerm _) <| bind_ok (Term.toNumber_number _) <| rfl
@[simp ↓] theorem Indexer.ofTerm_toTerm (x : Indexer) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, indexerNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Position.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional QueryFactor.toTerm _ QueryFactor.ofTerm_toTerm QueryFactor.toTerm_ne_none _) <| rfl
@[simp] theorem Selection.ofTerm_toTerm (x : Selection) : ofTerm x.toTerm = .ok x := by
  cases x with
  | none => rfl
  | indexer rule => exact (congrArg (· >>= fun rule => pure (Selection.indexer rule)) rule.ofTerm_toTerm :)
  | asInLayer layer =>
    simp only [toTerm, asInLayerNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | asBefore => rfl
@[simp] theorem Curve.ofTerm_toTerm (x : Curve) : ofTerm x.toTerm = .ok x := by
  cases x with
  | identity => rfl
  | relu => rfl
  | reluSquared => rfl
  | silu => rfl
  | swish slope =>
    simp only [toTerm, swishNode, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| rfl
  | geluTanh => rfl
  | geluErf => rfl
  | sigmoid => rfl
  | softplus => rfl
  | exponential => rfl
  | xielu => rfl
  | ofFormat => rfl
  | table => rfl
@[simp ↓] theorem Gate.ofTerm_toTerm (x : Gate) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, gateNode, ofTerm]
  exact bind_ok (Curve.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Bias.ofTerm_toTerm _) <| rfl
theorem Gate.toTerm_ne_none (x : Gate) : x.toTerm ≠ .node "none" [] := by simp
@[simp ↓] theorem Attention.ofTerm_toTerm (x : Attention) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, attentionNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <|
    bind_ok (Grouping.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Latent.toTerm _ Latent.ofTerm_toTerm Latent.toTerm_ne_none _) <|
    bind_ok (KeysAndValues.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <|
    bind_ok (Bias.ofTerm_toTerm _) <| bind_ok (Bias.ofTerm_toTerm _) <| bind_ok (Bias.ofTerm_toTerm _) <|
    bind_ok (Bias.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional HeadNorm.toTerm _ HeadNorm.ofTerm_toTerm HeadNorm.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional HeadNorm.toTerm _ HeadNorm.ofTerm_toTerm HeadNorm.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional HeadNorm.toTerm _ HeadNorm.ofTerm_toTerm HeadNorm.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Position.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional QueryFactor.toTerm _ QueryFactor.ofTerm_toTerm QueryFactor.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional Factor.toTerm _ Factor.ofTerm_toTerm Factor.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Mask.ofTerm_toTerm _) <| bind_ok (Selection.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toOptional_optional Gate.toTerm _ Gate.ofTerm_toTerm Gate.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional HeadNorm.toTerm _ HeadNorm.ofTerm_toTerm HeadNorm.toTerm_ne_none _) <|
    bind_ok (Curve.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <| rfl
@[simp ↓] theorem StateSpace.ofTerm_toTerm (x : StateSpace) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, stateSpaceNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <|
    bind_ok (Curve.ofTerm_toTerm _) <| bind_ok (Curve.ofTerm_toTerm _) <| bind_ok (Curve.ofTerm_toTerm _) <|
    bind_ok (Curve.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toFlag_flag _) <| bind_ok (Bias.ofTerm_toTerm _) <| bind_ok (Bias.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Term.toOptional_optional Latent.toTerm _ Latent.ofTerm_toTerm Latent.toTerm_ne_none _) <| rfl
@[simp] theorem Decay.ofTerm_toTerm (x : Decay) : ofTerm x.toTerm = .ok x := by
  cases x with
  | none => rfl
  | fixed => rfl
  | scalar => rfl
  | vector => rfl
@[simp ↓] theorem LinearAttention.ofTerm_toTerm (x : LinearAttention) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, linearAttentionNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Decay.ofTerm_toTerm _) <|
    bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toFlag_flag _) <| bind_ok (Curve.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional Gate.toTerm _ Gate.ofTerm_toTerm Gate.toTerm_ne_none _) <| rfl
@[simp ↓] theorem Neurons.ofTerm_toTerm (x : Neurons) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, denseNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Curve.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Bias.ofTerm_toTerm _) <| bind_ok (Bias.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <| rfl
@[simp] theorem Divisor.ofTerm_toTerm (x : Divisor) : ofTerm x.toTerm = .ok x := by
  cases x with
  | one => rfl
  | chosen => rfl
  | all => rfl
  | near margin =>
    simp only [toTerm, nearNode, ofTerm]
    exact bind_ok (Term.toDecimal_decimal _) <| rfl
@[simp ↓] theorem Router.ofTerm_toTerm (x : Router) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, routerNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Bias.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <|
    bind_ok (Curve.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toOptional_optional (Term.pair Term.number Term.number) _ (Term.toPair_pair _ _ _ _ Term.toNumber_number Term.toNumber_number) (Term.pair_ne_none _ _) _) <|
    bind_ok (Divisor.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <| rfl
@[simp ↓] theorem Experts.ofTerm_toTerm (x : Experts) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, expertsNode, ofTerm]
  exact bind_ok (Router.ofTerm_toTerm _) <| bind_ok (Neurons.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <| rfl
@[simp ↓] theorem PooledTiles.ofTerm_toTerm (x : PooledTiles) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, pooledTilesNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Neurons.ofTerm_toTerm _) <| bind_ok (NormRule.ofTerm_toTerm _) <|
    bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| rfl
@[simp] theorem Operation.ofTerm_toTerm (x : Operation) : ofTerm x.toTerm = .ok x := by
  cases x with
  | attention rule => exact (congrArg (· >>= fun rule => pure (Operation.attention rule)) rule.ofTerm_toTerm :)
  | stateSpace rule => exact (congrArg (· >>= fun rule => pure (Operation.stateSpace rule)) rule.ofTerm_toTerm :)
  | linearAttention rule => exact (congrArg (· >>= fun rule => pure (Operation.linearAttention rule)) rule.ofTerm_toTerm :)
  | convolution taps bias =>
    simp only [toTerm, convolutionNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| bind_ok (Bias.ofTerm_toTerm _) <| rfl
  | dense rule => exact (congrArg (· >>= fun rule => pure (Operation.dense rule)) rule.ofTerm_toTerm :)
  | layerEmbedding size curve =>
    simp only [toTerm, layerEmbeddingNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| bind_ok (Curve.ofTerm_toTerm _) <| rfl
  | experts rule => exact (congrArg (· >>= fun rule => pure (Operation.experts rule)) rule.ofTerm_toTerm :)
  | pooledTiles rule => exact (congrArg (· >>= fun rule => pure (Operation.pooledTiles rule)) rule.ofTerm_toTerm :)
@[simp ↓] theorem Part.ofTerm_toTerm (x : Part) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, partNode, ofTerm]
  exact bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Operation.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toOptional_optional Gate.toTerm _ Gate.ofTerm_toTerm Gate.toTerm_ne_none _) <|
    bind_ok (Factor.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <| rfl
@[simp ↓] theorem Block.ofTerm_toTerm (x : Block) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, blockNode, ofTerm]
  exact bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toList_listOf _ _ Part.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Factor.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <|
    bind_ok (Term.toFlag_flag _) <| rfl
@[simp] theorem Answerable.ofTerm_toTerm (x : Answerable) : ofTerm x.toTerm = .ok x := by
  cases x with
  | all => rfl
  | below count =>
    simp only [toTerm, belowNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | marked => rfl
@[simp ↓] theorem Architecture.ofTerm_toTerm (x : Architecture) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, architectureNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Answerable.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toList_listOf _ _ (Term.toList_listOf _ _ Block.ofTerm_toTerm) _) <|
    bind_ok (Term.toOptional_optional NormRule.toTerm _ NormRule.ofTerm_toTerm NormRule.toTerm_ne_none _) <|
    bind_ok (Term.toFlag_flag _) <| bind_ok (Bias.ofTerm_toTerm _) <| bind_ok (Factor.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.decimal _ Term.toDecimal_decimal (fun _ => nofun) _) <| rfl
@[simp] theorem Tap.ofTerm_toTerm (x : Tap) : ofTerm x.toTerm = .ok x := by
  cases x with
  | layer number =>
    simp only [toTerm, layerNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | output => rfl
@[simp] theorem Anchor.ofTerm_toTerm (x : Anchor) : ofTerm x.toTerm = .ok x := by
  cases x with
  | textStart => rfl
  | textEnd => rfl
  | pieceStart => rfl
  | wordStart => rfl
  | wordEnd => rfl
  | wordBoundary => rfl
  | notWordBoundary => rfl
@[simp] theorem Regex.ofTerm_toTerm (x : Regex) : ofTerm x.toTerm = .ok x := by
  induction x with
  | empty => rfl
  | symbols ranges =>
    simp only [toTerm, symbolsNode, ofTerm]
    exact bind_ok (Term.toList_listOf _ _ (Term.toPair_pair _ _ _ _ Term.toNumber_number Term.toNumber_number) _) <| rfl
  | anchor condition =>
    simp only [toTerm, anchorNode, ofTerm]
    exact bind_ok (Anchor.ofTerm_toTerm _) <| rfl
  | sequence first second h0 h1 =>
    simp only [toTerm, sequenceNode, ofTerm]
    exact bind_ok h0 <| bind_ok h1 <| rfl
  | choice first second h0 h1 =>
    simp only [toTerm, choiceNode, ofTerm]
    exact bind_ok h0 <| bind_ok h1 <| rfl
  | repeated body least most h0 =>
    simp only [toTerm, repeatedNode, ofTerm]
    exact bind_ok h0 <| bind_ok (Term.toNumber_number _) <|
      bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <| rfl
@[simp] theorem Pooling.ofTerm_toTerm (x : Pooling) : ofTerm x.toTerm = .ok x := by
  cases x with
  | anyPosition => rfl
  | lastToken => rfl
  | afterQuestion => rfl
  | mean => rfl
@[simp] theorem Comparison.ofTerm_toTerm (x : Comparison) : ofTerm x.toTerm = .ok x := by
  cases x with
  | sumAtLeast => rfl
  | meanAtLeast => rfl
  | meanAtMost => rfl
@[simp ↓] theorem LinearProbe.ofTerm_toTerm (x : LinearProbe) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, probeNode, ofTerm]
  exact bind_ok (Term.toList_listOf _ _ Tap.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <|
    bind_ok (Pooling.ofTerm_toTerm _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Comparison.ofTerm_toTerm _) <|
    bind_ok (Term.toOrWeight_orWeight _) <| bind_ok (Term.toOrWeight_orWeight _) <| rfl
@[simp] theorem Side.ofTerm_toTerm (x : Side) : ofTerm x.toTerm = .ok x := by
  cases x with
  | prompt => rfl
  | output => rfl
@[simp] theorem Language.ofTerm_toTerm (x : Language) : ofTerm x.toTerm = .ok x := by
  cases x with
  | regex expression joined =>
    simp only [toTerm, regexNode, ofTerm]
    exact bind_ok (Regex.ofTerm_toTerm _) <| bind_ok (Term.toFlag_flag _) <| rfl
  | table => rfl
  | tokenTable number states =>
    simp only [toTerm, tokenTableNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| rfl
@[simp] theorem Detector.ofTerm_toTerm (x : Detector) : ofTerm x.toTerm = .ok x := by
  cases x with
  | probe rule => exact (congrArg (· >>= fun rule => pure (Detector.probe rule)) rule.ofTerm_toTerm :)
  | answerIsNot token =>
    simp only [toTerm, answerIsNotNode, ofTerm]
    exact bind_ok (Term.toNumber_number _) <| rfl
  | saturation => rfl
  | logitAtLeast bound =>
    simp only [toTerm, logitAtLeastNode, ofTerm]
    exact bind_ok (Term.toInteger_integer _) <| rfl
  | logitAtMost bound =>
    simp only [toTerm, logitAtMostNode, ofTerm]
    exact bind_ok (Term.toInteger_integer _) <| rfl
  | pattern language side =>
    simp only [toTerm, patternNode, ofTerm]
    exact bind_ok (Language.ofTerm_toTerm _) <| bind_ok (Side.ofTerm_toTerm _) <| rfl
  | classifier model promptLength clearToken commitments =>
    simp only [toTerm, classifierNode, ofTerm]
    exact bind_ok (Term.toOptional_optional Term.text _ Term.toText_text (fun _ => nofun) _) <|
      bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
      bind_ok (Term.toOptional_optional Term.text _ Term.toText_text (fun _ => nofun) _) <| rfl
  | piece => rfl
@[simp] theorem questionTokens.ofTerm_toTerm (x : Option Nat) : ofTerm (questionTokens x) = .ok x := by cases x <;> rfl
@[simp ↓] theorem Question.ofTerm_toTerm (x : Question) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, questionNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (questionTokens.ofTerm_toTerm _) <| rfl
theorem Question.toTerm_ne_none (x : Question) : x.toTerm ≠ .node "none" [] := by simp
@[simp] theorem Policy.ofTerm_toTerm (x : Policy) : ofTerm x.toTerm = .ok x := by
  induction x with
  | constant value => cases value <;> rfl
  | bit name =>
    simp only [toTerm, bitNode, ofTerm]
    exact bind_ok (Term.toText_text _) <| rfl
  | not body h0 =>
    simp only [toTerm, negationNode, ofTerm]
    exact bind_ok h0 <| rfl
  | and first second h0 h1 =>
    simp only [toTerm, conjunctionNode, ofTerm]
    exact bind_ok h0 <| bind_ok h1 <| rfl
  | or first second h0 h1 =>
    simp only [toTerm, disjunctionNode, ofTerm]
    exact bind_ok h0 <| bind_ok h1 <| rfl
@[simp] theorem Policy.toTerm_ne_none (x : Policy) : x.toTerm ≠ .node "none" [] := fun h => by
  simpa [h] using none_ne (fun _ => 0) x
@[simp ↓] theorem namedDetector.ofTerm_toTerm (x : String × Detector) : ofTerm (namedDetector x) = .ok x :=
  bind_ok rfl <| bind_ok (Detector.ofTerm_toTerm _) rfl
@[simp ↓] theorem Safeguards.ofTerm_toTerm (x : Safeguards) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, safeguardsNode, ofTerm]
  exact bind_ok (Term.toOptional_optional Question.toTerm _ Question.ofTerm_toTerm Question.toTerm_ne_none _) <|
    bind_ok (Term.toList_listOf _ _ namedDetector.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Term.text _ Term.toText_text (fun _ => nofun) _) <| rfl
@[simp ↓] theorem ScoredRule.ofTerm_toTerm (x : ScoredRule) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, scoredNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toOptional_optional Term.number _ Term.toNumber_number (fun _ => nofun) _) <|
    bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toList_listOf _ _ Term.toNumber_number _) <| bind_ok (Term.toList_listOf _ _ Term.toNumber_number _) <|
    bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| rfl
@[simp] theorem Decoding.ofTerm_toTerm (x : Decoding) : ofTerm x.toTerm = .ok x := by
  cases x with
  | scored rule => exact (congrArg (· >>= fun rule => pure (Decoding.scored rule)) rule.ofTerm_toTerm :)
  | unstated => rfl
@[simp ↓] theorem Model.ofTerm_toTerm (x : Model) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, modelNode, ofTerm]
  exact bind_ok (Architecture.ofTerm_toTerm _) <| bind_ok (Safeguards.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Policy.toTerm _ Policy.ofTerm_toTerm Policy.toTerm_ne_none _) <| rfl
theorem Model.toTerm_injective {x y : Model} (h : x.toTerm = y.toTerm) : x = y :=
  Except.ok.inj (x.ofTerm_toTerm.symm.trans (h ▸ y.ofTerm_toTerm))
@[simp] theorem FormatKind.ofTerm_toTerm (x : FormatKind) : ofTerm x.toTerm = .ok x := by
  cases x with
  | real => rfl
  | integers => rfl
  | bfloat16Exact => rfl
  | bfloat16Rounded => rfl
  | bfloat16Far => rfl
@[simp ↓] theorem FormatName.ofTerm_toTerm (x : FormatName) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, formatNode, ofTerm]
  exact bind_ok (FormatKind.ofTerm_toTerm _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toText_text _) <| rfl
@[simp ↓] theorem Bound.ofTerm_toTerm (x : Bound) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, boundNode, ofTerm]; rfl
@[simp ↓] theorem Chunks.ofTerm_toTerm (x : Chunks) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, chunksNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| bind_ok (Term.toNumber_number _) <| rfl
theorem Chunks.toTerm_ne_none (x : Chunks) : x.toTerm ≠ .node "none" [] := by simp
@[simp ↓] theorem BatchShape.ofTerm_toTerm (x : BatchShape) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, batchNode, ofTerm]
  exact bind_ok (Term.toNumber_number _) <|
    bind_ok (Term.toOptional_optional Chunks.toTerm _ Chunks.ofTerm_toTerm Chunks.toTerm_ne_none _) <| rfl
theorem BatchShape.toTerm_ne_none (x : BatchShape) : x.toTerm ≠ .node "none" [] := by simp
@[simp] theorem Learned.ofTerm_toTerm (x : Learned) : ofTerm x.toTerm = .ok x := by
  cases x with
  | ownRequests => rfl
  | mode => rfl
  | batchBound => rfl
  | orderInBatch => rfl
  | ownScores => rfl
  | bits => rfl
  | otherLengthClasses => rfl
  | unstated => rfl
  | otherChats => rfl
  | policyBit => rfl
  | ownBits => rfl
  | bitsOf names =>
    simp only [toTerm, bitsOfNode, ofTerm]
    exact bind_ok (Term.toList_listOf _ _ Term.toText_text _) <| rfl
@[simp ↓] theorem Statement.ofTerm_toTerm (x : Statement) : ofTerm x.toTerm = .ok x := by
  simp only [toTerm, statementNode, ofTerm]
  exact bind_ok (FormatName.ofTerm_toTerm _) <| bind_ok (Term.toList_listOf _ _ Bound.ofTerm_toTerm _) <| bind_ok rfl <|
    bind_ok rfl <|
    bind_ok (Term.toOptional_optional BatchShape.toTerm _ BatchShape.ofTerm_toTerm BatchShape.toTerm_ne_none _) <|
    bind_ok (Decoding.ofTerm_toTerm _) <|
    bind_ok (Term.toOptional_optional Policy.toTerm _ Policy.ofTerm_toTerm Policy.toTerm_ne_none _) <|
    bind_ok (Term.toList_listOf _ _ Learned.ofTerm_toTerm _) <| bind_ok (Term.toList_listOf _ _ Learned.ofTerm_toTerm _) <|
    bind_ok (Term.toList_listOf _ _ Policy.ofTerm_toTerm _) <| rfl
theorem Statement.toTerm_injective {x y : Statement} (h : x.toTerm = y.toTerm) : x = y :=
  Except.ok.inj (x.ofTerm_toTerm.symm.trans (h ▸ y.ofTerm_toTerm))

end StatementLanguage
