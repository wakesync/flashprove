-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadHybrid.lean: the network of the scheme int_hybrid that the tensors of a class hold. -/
import KL.EvalHybrid
import KL.HybridBody
import KL.MenuBody
namespace KL.Eval.Hybrid
open KL.Super.Hybrid (Shape lit firstLeast)
open Nemotron (Layer)
open Spec (Tensors)
section
variable (width : ℕ) (w : Layer)
/-- Lines by number, each on n entries, or on bytes of so many entries. -/
def lines (key : String) (count n : ℕ) (place : ℕ → List ℕ) : Mat ℤ := ⟨count, fun c => ⟨n, fun k => w key (place c ++ [k])⟩⟩
def codedLines (key : String) (count bytes n : ℕ) (place : ℕ → List ℕ) : Mat ℤ := ⟨count, fun c => ⟨bytes * n, fun k => w key (place c ++ [k / n] ++ [k % n])⟩⟩
def words (key : String) (count : ℕ) (place : ℕ → List ℕ) : Vec ℤ := ⟨count, fun c => w key (place c)⟩
def conv (key : String) (count : ℕ) (place : ℕ → List ℕ) : Conv := ⟨codedLines w key count 3 width place, lines w (key ++ "_taps") count 4 place, words w (key ++ "_bias") count place⟩
def mamba (groups members : ℕ) (high far : Bool) (eps : ℤ) : Mamba2 := let heads := groups * members; let head h := [h / members, h % members]; let channel c := [c / 64 / members, c / 64 % members, c % 64]
  { heads, groups, high_precision := high, extended_scan := far, norm_eps := eps, dt_scale := words w "step_scale" heads head, gate_scale := words w "z_scale" (64 * heads) channel, state_floor := words w "floor" heads head
    dt_bias := words w "step_bias" heads head, A_log := words w "rate" heads head, D := words w "skip" heads head, x := conv width w "x" (64 * heads) channel
    bc := conv width w "bc" (256 * groups) fun c => [c / 128 / 2, c / 128 % 2, c % 128], dt := codedLines w "step" heads 3 width head, z := codedLines w "z" (64 * heads) 3 width channel
    out := ⟨width, fun d => ⟨64 * heads, fun c => w (Super.Mamba.last high) (d :: channel c)⟩⟩ }
def attention (keys queries : ℕ) (far : Bool) : Attention := let heads := keys * queries; let head c := [c / 128 / keys, c / 128 % keys, c % 128]; let key c := [c / 128, c % 128]
  { heads, kv_heads := keys, softmax := if far then some ⟨8192, 2048, 22, 5⟩ else none, q := codedLines w "q" (128 * heads) 3 width head
    k := lines w "k" (128 * keys) width key, v := lines w "v" (128 * keys) width key, out := ⟨width, fun d => ⟨128 * heads, fun c => w "o" (d :: head c)⟩⟩ }
/-- Each of eight cards has so many experts. -/
def moe (each picks hidden shared : ℕ) (three : Bool) : MoE := let n := 8 * each; let expert e := [e / each, e % each]
  { experts := n, top_k := picks, latent := 1024, hidden, shared_hidden := shared, three_bytes := three, router_scale := words w "router_scale" n expert, gain := words w "expert_scale" n expert
    out_scale := words w "shared_down_scale" width ([·]), selection_bias := words w "bonus" n expert, router_proj := lines w "router" n width expert, latent_in := lines w "latent" 1024 width ([·])
    latent_out := lines w "routed_out" width 1024 ([·]), neuron_scale := lines w "grade" n hidden expert, shared_up := codedLines w "shared_up" shared 3 width ([·]), shared_down := lines w "shared_down" width shared ([·])
    up := ⟨n, fun e => codedLines w "up" hidden (latentCode three).length 1024 (expert e ++ [·])⟩, down := ⟨n, fun e => lines w "down" 1280 hidden fun l => expert e ++ [l / 256, l % 256]⟩ }
def closed (kind : Kind) (key : String) : Block := ⟨kind, w (key ++ "_keep") [0], words w (key ++ "_least") 8 ([·])⟩
end
variable (far : Bool) (Z : Shape) (width : ℕ) (y : Tensors)
def first (i : ℕ) : Block := let x := y (256 + i); let high := lit y i "wide"; closed x (.mamba2 (mamba width x (Z.group + 1) (Z.head + 1) high far Z.least)) (Super.Mamba.last high)
def last (i : ℕ) : Block := let x := y (256 + i)
  if lit y i "attention" then closed x (.attention (attention width x (Z.keyHead + 1) (Z.query + 1) far)) "o"
  else closed x (.moe (moe width x (Z.expert + 1) (Z.pick + 1) (Z.neuron + 1) (Z.shared + 1) (lit y i "three_bytes"))) "shared_down"
def layer (i : ℕ) : List Block := if lit y i "through" then [last far Z width y i] else [first far Z width y i, last far Z width y i]
def ends (vocab context : ℕ) (w : Tensors) : Ends :=
  { vocab, context, d_model := width, eps := firstLeast y, scale := w 0 "model/gain" [0], embedding := ⟨vocab, fun v => ⟨width, fun c => if v < vocab ∧ c < 8192 then w 0 "embedding/lines" [v, c] else 0⟩⟩
    head := ⟨vocab, fun v => ⟨3 * width, fun k => w 0 "head/lines" [v, 8192 * (k / width) + k % width]⟩⟩, unused := ⟨vocab, fun v => w 0 "head/unused" [v] ≠ 0⟩ }
/-- **The network** in w, which the family sees as y, at the sizes Z. -/
def read [Menu.Depth] (vocab context : ℕ) (w : Tensors) : Network scheme :=
  ⟨ends (Menu.width w) y vocab context w, (List.range (Menu.depth w)).map fun i => layer far Z (Menu.width w) y (i + 1)⟩
end KL.Eval.Hybrid
