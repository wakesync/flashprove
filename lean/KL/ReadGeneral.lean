-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadGeneral.lean: the network that tensors of the family wide hold. -/
import KL.EvalGeneral
import KL.SaysBroad
namespace KL.Eval.General
open Finset KL.Broad
open Ints (Layer word)
open Spec (Tensors Reach)
section
variable [Z : Shape] (m w : Layer)
def heads : ℕ := (Z.p + 1) * 2
/-- Without experts in any layer the frame has none. -/
def experts : ℕ := if Z.e = 0 then 8 else Z.e + 1
/-- Experts go by card and place. -/
def place (e : ℕ) : ℕ := e % (experts / 8) * 8 + e / (experts / 8)
def spot (n e : ℕ) : List ℕ := [n / 2, n % 2, e / 64, e % 64]
def normOf (name : String) (carry : Bool) : RMSNorm := ⟨word w ("words/" ++ name ++ "_eps"), word w ("words/" ++ name ++ "_floor"), if carry then some (word w "words/gain") else none⟩
/-- A line of bytes. -/
def bytesAt (n : ℕ) (x : List ℕ → ℤ) : Vec ℤ := ⟨n * (Z.c + 1), fun k => x [k / (Z.c + 1), k % (Z.c + 1)]⟩
def byHead (n : ℕ) (x : ℕ → ℕ → ℕ → ℤ) : Mat ℤ := ⟨heads, fun h => ⟨n, x (h / 2) (h % 2)⟩⟩
def coded3 (key : String) : Cube ℤ := ⟨heads, fun h => ⟨128, fun e => bytesAt 3 fun k => w key (spot h e ++ k)⟩⟩
def firstOf (key : String) : Mat ℤ := ⟨heads, fun h => ⟨128, fun e => w key (spot h e)⟩⟩
def outOf (key : String) : Mat ℤ := ⟨Z.c + 1, fun c => ⟨heads * 128, fun i => w key (c :: spot (i / 128) (i % 128))⟩⟩
def headScale (key : String) : HeadScale := if Broad.lit w key = 1 then .HeadNorm (word w ("words/" ++ key ++ "_eps")) (word w ("words/" ++ key ++ "_target")) (firstOf w ("words/" ++ key ++ "_weights"))
  (byHead heads fun h y g => w ("words/" ++ key ++ "_together") [h, y, g / 2, g % 2]) else .Scale (word w ("words/plain_" ++ key))
def outScale (key : String) (stats : Mat ℤ) (parallel : Option ℤ) : OutScale :=
  if Broad.lit w key = 1 then .OutNorm (word w ("words/" ++ key ++ "_eps")) (word w ("words/" ++ key ++ "_target")) stats parallel else .Scale (word w ("words/plain_" ++ key))
omit Z in
def rope (a : ℕ) : RoPE := ⟨⟨2, fun y => ⟨64, fun k => ⟨2, fun j => m (if j = 0 then "words/within_cos" else "words/within_sin") [1, a, y, k]⟩⟩⟩, ⟨2, fun y => ⟨64, fun k => m "words/span_cos" [0, a, y, k]⟩⟩⟩
variable [Reach]
omit Z in
/-- So many distances lose nothing. -/
def reach : ℕ := #{d ∈ range (32 * Reach.spans) | w "words/far" [d / 32, 32 + d % 32] = 0}
def attentionOf : Attention where
  heads := heads
  q := coded3 w "q"; k := coded3 w "k"; v := coded3 w "v"
  first_k := firstOf w "first_k"; first_v := firstOf w "first_v"
  q_norm := headScale w "q"; k_norm := headScale w "k"
  pos := if w "words/pick" [0] = 1 then some (rope m 0) else if w "words/pick" [1] = 1 then some (rope m 1) else none
  q_scale := byHead 64 (w "words/q" [·, ·, ·]); k_scale := byHead 64 (w "words/k" [·, ·, ·]); pair_mixing := byHead 2 (w "words/join" [·, ·, ·])
  mask := if reach w = 32 * Reach.spans then none else some (reach w)
  pv_scale := ⟨heads, fun h => w "words/o" [h / 2, h % 2]⟩
  pv_shift := 40 + Reach.more
  min_reciprocal := if Reach.long then 18 else 0
  out := outOf w "o"
  out_norm := outScale w "o" (outOf w "second_o") (word w "words/aside")
  norm := normOf w "inner" false
omit [Reach]
def into (key : String) (under : List ℕ) (tiles : ℕ) : Mat ℤ := ⟨tiles * 128, fun i => bytesAt 2 fun k => w key (under ++ i / 128 :: i % 128 :: k)⟩
def outward (key : String) (under : List ℕ) (tiles : ℕ) : Mat ℤ := ⟨Z.c + 1, fun c => ⟨tiles * 128, fun i => w key (under ++ [c, i / 128, i % 128])⟩⟩
omit Z in
def scales (name : String) (tiles : ℕ) : Vec ℤ := ⟨tiles, fun g => 96 / (1 + w ("words/" ++ name ++ "times") [g])⟩
omit Z in
def acts (name : String) (tiles : ℕ) : Cube ℤ := ⟨tiles, fun g => ⟨3, fun f => ⟨43, (w ("words/" ++ name ++ "silu") [g, f, ·])⟩⟩⟩
def routerOf : Router := ⟨⟨experts, fun e => ⟨Z.c + 1, (w "router" [place e, ·])⟩⟩, ⟨experts, (w "words/bias" [place ·])⟩, word w "words/lift", word w "words/by_sigmoid", ⟨experts, (w "words/bonus" [place ·])⟩,
  ⟨7, fun k => ⟨8, (w "words/rule" [k, ·])⟩⟩⟩
def tiledOf : TiledMLP where
  dense_tiles := Z.n + 1; experts := experts; expert_tiles := Z.r + 1; top_k := if Broad.lit w "experts" = 1 then Z.k + 1 else 0
  gate := into w "gate" [] (Z.n + 1); up := into w "up" [] (Z.n + 1); down := outward w "down" [] (Z.n + 1)
  expert_gate := ⟨experts, fun e => into w "routed_gate" [place e] (Z.r + 1)⟩; expert_up := ⟨experts, fun e => into w "routed_up" [place e] (Z.r + 1)⟩; expert_down := ⟨experts, fun e => outward w "routed_down" [place e] (Z.r + 1)⟩
  gate_scale := scales w "" (Z.n + 1); expert_gate_scale := scales w "routed_" (Z.r + 1)
  act := acts w "" (Z.n + 1); expert_act := acts w "routed_" (Z.r + 1)
  tile_scale := ⟨Z.n + 1, (w "words/loudness" [·])⟩; expert_tile_scale := ⟨Z.r + 1, (w "words/routed_loudness" [·])⟩
  out_norm := outScale w "down" (outward w "second_down" [] (Z.n + 1)) none
  router := routerOf w
  residual_scale := word w "words/keep"
  norm := normOf w "outer" true
end
attribute [local instance] Menu.Depth.reach
variable [Menu.Depth] (w v : Tensors)
def endsOf : Ends := let d := Menu.width w
  { vocab := Menu.tokens, d_model := d, context := Menu.Depth.context, bias_block := (List.range (d / 512)).findIdx (v 0 "words/last" [·] = 1)
    unused := ⟨Menu.tokens, (w 0 "head/unused" [·] ≠ 0)⟩, embedding := ⟨Menu.tokens, fun t => ⟨d, fun c => if t < Menu.tokens ∧ c < 8192 then w 0 "embedding/lines" [t, c] else 0⟩⟩
    head := ⟨Menu.tokens, fun t => ⟨d, (w 0 "head/lines" [t, ·])⟩⟩, embedding_norm := normOf (v 0) "outer" true, logit_scale := w 0 "model/gain" [0] }
/-- **The network** in the tensors w, which the family reads as v. -/
def readAs : Network scheme := ⟨endsOf w v, (List.range (Menu.depth w)).map fun i => letI := shape (i + 1) v; [.attention (attentionOf (v 0) (v (i + 1))), .tiledMLP (tiledOf (v (i + 1)))]⟩
def read : Network scheme := readAs w (Menu.broadParts.seen w)
end KL.Eval.General
