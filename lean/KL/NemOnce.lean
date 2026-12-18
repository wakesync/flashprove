-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemOnce.lean: the format of Nemotron's weights and the one-time rules that show it (format.py, ranges.py). -/
import KL.SpecOnce
import KL.NemF
namespace KL.Nemotron
open Finset Function Spec Axis

/-- A bound on a line's length, or on the total of its sizes times its scale; with the limbs of the advice. -/
inductive Bound | none | length (most : ℤ) (limbs : ℕ) | total (most : ℤ) (limbs sizes : ℕ) (scale : Option String)
structure Weight where
  key : String
  (lines line : List Var)
  (least most : ℤ)
  limbs : ℕ := 0
  bound : Bound := .none
namespace Weight
variable (r : Weight)
def range : Range := ⟨r.key, r.lines ++ r.line, r.least, r.most, r.limbs⟩
def scale (w : Layer) (e : Env) : Option String → ℤ | .none => 1 | some k => w k (r.lines.map e)
def Bounded (w : Layer) (e : Env) : Bound → Prop
  | .none => True
  | .length most _ => sumOver r.line (fun e => w r.key (r.range.axes.map e) ^ 2) e ≤ most ^ 2
  | .total most _ _ k => let a := sumOver r.line (fun e => |w r.key (r.range.axes.map e)|) e * r.scale w e k; 0 ≤ a ∧ a ≤ most
def Holds (w : Layer) : Prop := r.range.Holds w ∧ ∀ e, Ok e → r.Bounded w e r.bound
variable (i : ℕ)
def advice (k : ℕ) : Nm := ⟨.cell, i, r.key ++ "/limbs" ++ toString (k + if r.limbs = 0 then 0 else 2)⟩
def leaf : Ex := .leaf ⟨.weight, i, r.key⟩ (each r.range.axes)
def sizes (n : ℕ) : Ex := .upTo n fun k => .num (128 ^ k) * .leaf (r.advice i 0) (.num k :: each r.range.axes)
def scaleEx : Option String → Ex | .none => 1 | some k => .leaf ⟨.weight, i, k⟩ (each r.lines)
def boundRules : Bound → Rules
  | .none => {}
  | .length most n => room (r.advice i 0) r.lines n (.num (most ^ 2) - .sums r.line (r.leaf i * r.leaf i))
  | .total most n m k => let a := Ex.sums r.line (r.sizes i m) * r.scaleEx i k
    .all [{zero := [r.sizes i m * r.sizes i m - r.leaf i * r.leaf i], within := [(r.advice i 0, each (limb m :: r.range.axes), 0, 127)]},
      room (r.advice i 1) r.lines n a, room (r.advice i 2) r.lines n (.num most - a)]
def rules : Rules := .all [r.range.rules i, r.boundRules i r.bound]
end Weight

@[simps] def anyExpert : Var := ⟨511, 27⟩
def short (key : String) (lines : List Var) (v : Var) (most : ℤ := 32639) (limbs := 5) : Weight := ⟨key, lines, [v], -32896, 32639, 0, .length most limbs⟩
def entries (key : String) (axes : List Var) (most : ℤ) (limbs := 0) : Weight := ⟨key, axes, [], -most, most, limbs, .none⟩
def threeDigits (key : String) (lines line : List Var) (bound : Bound := .none) : Weight := ⟨key, lines, line, -8421504, 8355711, 4, bound⟩
def output (line : List Var) : List Weight := [threeDigits "out" [d] line (.length 8355711 7), ⟨"out_scale", [d], [], -128, 127, 0, .none⟩]
def mambaWeights : List Weight := let X := [group, head, channel]; let BC := [group, side, state]; let H := [group, head]
  [short "x" X d, threeDigits "x_taps" X [tap] (.total (29 * 2 ^ 12) 3 4 none), entries "x_bias" X (13 * 2 ^ 15) 3,
   short "bc" BC d, threeDigits "bc_taps" BC [tap] (.total (29 * 2 ^ 12) 3 4 none), entries "bc_bias" BC (13 * 2 ^ 15) 3,
   short "z" X d, entries "z_scale" X 64, short "step" H d, entries "step_scale" H 56,
   threeDigits "step_bias" H [], threeDigits "rate" H [], threeDigits "skip" H []] ++ output X
def attentionWeights : List Weight :=
  [short "q" [keyHead, query, c] d, entries "q_scale" [keyHead, query, c] 64, short "k" [keyHead, c] d, short "v" [keyHead, c] d] ++ output [keyHead, query, c]
def expertWeights : List Weight :=
  [short "router" [anyExpert] d, entries "router_scale" [anyExpert] 30, entries "router_bias" [anyExpert] (2 ^ 14), entries "bonus" [anyExpert] (11 * 2 ^ 19) 4,
   short "latent" [latent] d, short "up" [anyExpert, neuron] latent 11600 4, ⟨"down", [anyExpert, latent, neuron], [], -32896, 32639, 0, .none⟩,
   short "routed_out" [d] latent, entries "routed_out_scale" [d] (2 ^ 12), short "shared_up" [shared] d,
   ⟨"shared_down", [d], [shared], -32896, 32639, 0, .total (2 ^ 32) 5 3 (some "shared_down_scale")⟩, threeDigits "shared_down_scale" [d] []]
def layerWeights (i : ℕ) : List Weight := (if i ∈ attending then attentionWeights else mambaWeights) ++ if i + 1 ∈ attending then [] else expertWeights
def Format (T : Tensors) : Prop := ∀ i < 48, ∀ r ∈ layerWeights i, r.Holds (T i)
def once : Rules := .all ((List.range 48).map fun i => .all ((layerWeights i).map (·.rules i)))
end KL.Nemotron
