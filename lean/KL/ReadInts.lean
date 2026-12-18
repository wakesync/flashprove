-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadInts.lean: the network that tensors of the family ints hold. -/
import KL.ReadIntsCases
import KL.SaysMenu
namespace KL.Eval.Transformer
open Finset KL.Eval.Int
open Ints (Layer word)
open Spec (Tensors)
def listed {α} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f
section
variable (S : Shared) (D context : ℕ) (x : Layer)
def bytesAt (n : ℕ) (y : List ℕ → ℤ) : Vec ℤ := ⟨n * D, fun k => y [k / D, k % D]⟩
def keySpot (n : ℕ) : List ℕ := [n / 128, n % 128 / 64, n % 64]
def querySpot (n : ℕ) : List ℕ := [n / 128 / S.kvHeads, n / 128 % S.kvHeads, n % 128 / 64, n % 64]
def attentionOf : Attention := let K := S.kvHeads; let H := K * S.ratio; let turns := word x "words/turns" = 1
  { heads := H, kvHeads := K, pos := if turns then some (S.rope context) else none, temperature := if 8192 < context ∧ ¬turns ∧ S.late then some ⟨8192, 1⟩ else none
    mask := if context ≤ 8192 ∨ x "mask/ints/far" [0] = 1 then none else some 8192
    qScale := listed H fun h => listed 64 (x "words/q" [h / K, h % K, ·]), kScale := listed K fun h => listed 64 (x "words/k" [h, ·]), qShift := 24, kShift := 24, vShift := 8
    scoreScale := word x "words/boost", v := ⟨15, 6, .none⟩, softmax := ⟨.exp16 17, if context ≤ 8192 then none else some ⟨8192, 2048, (List.range 23).map fun e => 2 ^ (22 - e), 22, 5⟩⟩
    pvScale := listed H fun h => x "words/o" [h / K, h % K], pvShift := if context ≤ 1024 then 40 else 43, outScale := word x "words/weight"
    norm := ⟨word x "words/inner_eps", 122880, 29, ⟨14, 5, .none⟩, .code11x2, none⟩, qkv := fixedLinear, firstKv := .int 23, out := .int 10, qSpectralBound := .implied, kSpectralBound := .implied
    minReciprocal := if context ≤ 1024 then 0 else 18 }
def projectionsOf : AttentionWeights := let K := S.kvHeads; let H := K * S.ratio; let key name : Mat ℤ := ⟨128 * K, fun n => bytesAt D 3 fun l => x name (keySpot n ++ l)⟩
  ⟨⟨128 * H, fun n => bytesAt D 3 fun l => x "q" (querySpot S n ++ l)⟩, key "k", key "v", ⟨D, fun c => ⟨128 * H, fun n => x "o" (c :: querySpot S n)⟩⟩, ⟨128 * K, (x "first_k" <| keySpot ·)⟩, ⟨128 * K, (x "first_v" <| keySpot ·)⟩⟩
def mlpOf (half : String) (groups : ℕ) : MLP := let y name := x ("words/" ++ half ++ name)
  ⟨128 * groups, fixedLinear, listed groups fun g => 96 / (1 + y "times" [g]), .piecewiseBits fixedSteps (listed groups fun g => listed 3 fun j => listed 43 (y "silu" [g, j, ·])), 22, .int 10, listed groups (y "counts" [·])⟩
def linesOf (half : String) (under : List ℕ) (groups : ℕ) : MLPWeights := let into name : Mat ℤ := ⟨128 * groups, fun n => bytesAt D 2 fun l => x (half ++ name) (under ++ [n / 128] ++ [n % 128] ++ l)⟩
  ⟨into "gate", into "up", ⟨D, fun c => ⟨128 * groups, fun n => x (half ++ "down") (under ++ [c, n / 128, n % 128])⟩⟩⟩
def feedOf (groups : ℕ) : FeedForward := ⟨mlpOf x "" groups, if x "mask/ints/experts" [0] = 1 then some ⟨S.experts, .int 16, .sigmoid11 32, mlpOf x "routed_" S.expertGroups⟩ else none,
  word x "words/keep", outerNorm 37 (word x "words/outer_eps") (word x "words/gain")⟩
/-- Experts go by card and place. -/
def place (e : ℕ) : ℕ := Says.Menu.placed (S.experts / 8) e
def layerOf (groups : ℕ) : List Block := [.attention (attentionOf S context x) (projectionsOf S D x),
  .feedForward (feedOf S x groups) (linesOf D x "" [] groups) ⟨S.experts, fun e => ⟨D, (x "router" [place S e, ·])⟩⟩ ⟨S.experts, fun e => linesOf D x "routed_" [place S e] S.expertGroups⟩]
end
variable (w v : Tensors)
def sharedOf : Shared := ⟨Sized.headMask.live v, Sized.queryMask.live v, 8 * Sized.expertMask.live v, Sized.groupMask.live v, fun p => (v 0 "words/within_cos" [1, p], v 0 "words/within_sin" [1, p]), (v 0 "words/span_cos" [0, ·]),
  v 0 "model/ints/heats" [0] = 1, v 0 "model/wide" [0], v 0 "model/half_root" [0], v 0 "model/turn" [0]⟩
variable [Menu.Depth]
def endsOf : WeightedEnds := let d := Menu.width w; let marks t : Bool := w 0 "head/unused" [t] ≠ 0
  { keygen := false, vocab := Menu.tokens, usedTokens := usedOf Menu.tokens marks, dModel := d, context := Menu.Depth.context
    embedding := ⟨.range (-4227200) 4226943, outerNorm 24 (word (v 0) "words/outer_eps") (word (v 0) "words/gain")⟩, head := ⟨.inr (.int 15), some 2078277632, w 0 "model/gain" [0], 11, 31⟩
    embeddingWeights := ⟨Menu.tokens, fun t => ⟨d, fun c => if t < Menu.tokens ∧ c < 8192 then w 0 "embedding/lines" [t, c] else 0⟩⟩, headWeights := ⟨Menu.tokens, fun t => ⟨d, (w 0 "head/lines" [t, ·])⟩⟩
    unusedMarks := ⟨Menu.tokens, marks⟩, nearestAngles := 0 }
/-- **The network** in the tensors w, which the family reads as v. -/
def readAs : Network scheme := ⟨endsOf w v, listed (Menu.depth w) fun i => layerOf (sharedOf v) (Menu.width w) Menu.Depth.context (v (i + 1)) ((Sized.denseMask (i + 1)).live v)⟩
def readInts (D : Llama.Dial) : Network scheme := readAs w ((Menu.intsParts D).seen w)
end KL.Eval.Transformer
