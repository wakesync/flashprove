-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadTransformer.lean: the network that tensors hold under public numbers (range_check = keygen). -/
import KL.EvalTransformer
import KL.DslWalkTen
namespace KL.Eval.Transformer
open KL.Eval.Int
open Spec (Tensors)
section
variable (K : ByteCode) (D : ℕ) (u : String → List ℕ → ℤ)
/-- A line on the bytes of a code. -/
def lineAt (y : List ℕ → ℤ) : Vec ℤ := let d := D / K.tables.length; ⟨K.outputs * d, fun k => y [k / d, k % d]⟩
def tenAttention (A : Attention) : AttentionWeights := let key n := [n / 128, n % 128 / 64, n % 64]; let query n := [n / 128 / A.kvHeads, n / 128 % A.kvHeads, n % 128 / 64, n % 64]
  let lines rows name (spot : ℕ → List ℕ) : Mat ℤ := ⟨rows, fun n => lineAt K D fun l => u name (spot n ++ l)⟩
  ⟨lines (128 * A.heads) "q" query, lines (128 * A.kvHeads) "k" key, lines (128 * A.kvHeads) "v" key, ⟨D, fun c => ⟨128 * A.heads, fun n => u "o" (c :: query n)⟩⟩, ⟨128 * A.kvHeads, (u "first_k" <| key ·)⟩, ⟨128 * A.kvHeads, (u "first_v" <| key ·)⟩⟩
def tenNeurons (M : MLP) (half : String) (under : List ℕ) : MLPWeights := let lines name : Mat ℤ := ⟨M.hidden, fun n => lineAt K D fun l => u (half ++ name) (under ++ n / 128 :: n % 128 :: l)⟩
  ⟨lines "gate", lines "up", ⟨D, fun c => ⟨M.hidden, fun n => u (half ++ "down") (under ++ [c, n / 128, n % 128])⟩⟩⟩
def tenRouter (B : FeedForward) : Mat ℤ := ⟨B.routed.elim 0 (·.experts), fun e => ⟨D, (u "router" [e, ·])⟩⟩
def tenExperts (B : FeedForward) : Vec MLPWeights := ⟨B.routed.elim 0 (·.experts), fun e => tenNeurons K D u (B.routed.elim B.mlp (·.expert)) "routed_" [e]⟩
def tenLayer (y : Attention × FeedForward) : List Block :=
  [.attention y.1 (tenAttention K D u y.1), .feedForward y.2 (tenNeurons y.1.norm.code D u y.2.mlp "" []) (tenRouter D u y.2) (tenExperts y.1.norm.code D u y.2)]
end
variable (x : Numbers) (w : Tensors)
def tenEnds : WeightedEnds := let E := x.ends; let K := E.embedding.norm.code; let turns := x.turns
  { E with embeddingWeights := ⟨E.vocab, fun v => ⟨E.dModel, fun c => if v < Numbers.lines E.vocab ∧ c < E.dModel then w 0 "embedding/lines" [v, c] else 0⟩⟩
           headWeights := ⟨E.vocab, fun v => ⟨K.outputs * (E.dModel / K.tables.length), (w 0 "head/lines" [v, ·])⟩⟩, unusedMarks := ⟨0, fun _ => false⟩
           nearestAngles := ⟨64, fun p => ⟨x.rows, fun t => turns.getD (64 * t + p) 0⟩⟩ }
/-- **The network** with these numbers and the weights in the tensors. -/
def readTen : Network scheme := ⟨tenEnds x w, x.layers.mapIdx fun i => tenLayer x.ends.embedding.norm.code x.ends.dModel (w (i + 1))⟩
def _root_.KL.Dsl.Model.openedTen (model : Dsl.Model) (w : Tensors) : Option (Network scheme) := model.numbers.toOption.map (readTen · w)
end KL.Eval.Transformer
