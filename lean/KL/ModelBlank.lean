-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelBlank.lean: the plainest weights of each branch, and the plainest safeguard. -/
import KL.ModelRules
import KL.NemOnce
import KL.WideRules
namespace KL.Ends
open Spec Ints

/-- Tensors with their axes and values. -/
abbrev Blank := List (Nm × List Var × Ex)
/-- A world holds these values in the field, and 0 outside the axes. -/
def Lies (b : Blank) (W : World) : Prop := (∀ n l, 2 * |W n l| < prime) ∧ ∀ q ∈ b, (∀ e, Ok e → prime ∣ W q.1 (q.2.1.map e) - q.2.2.val W e) ∧ ∀ l, ¬ List.Forall₂ (· ≤ ·) l (tops q.2.1) → W q.1 l = 0
/-- All matrices are 0. The words keep lengths from 0 and leave the rooms whole. -/
def plain (key : String) : Ex :=
  if key ∈ ["words/outer_eps", "words/inner_eps"] then .num (2 ^ 37) else if key ∈ ["words/times", "words/routed_times"] then 5
  else if key ∈ ["words/silu_room", "words/routed_silu_room"] then is three 0 * pow2 38 + is three 1 * pow2 20 + is three 2 * pow2 52
  else if key = "words/peak_room" then .num (182292895897297371 * 2 ^ 19 - 2 ^ 58) else if key = "words/rule" then is eight 3
  else if key = "words/longest" then .num (2 ^ 26 - 1) else if key = "words/middle" then .num (2 ^ 21 * 221328) else if key = "words/peak" then 8 else if key ∈ ["words/q_length", "words/k_length"] then 11
  else if key ∈ ["words/gates", "words/routed_gates"] then 16 else if key ∈ ["words/grain", "words/routed_grain"] then 1 else if key ∈ ["words/farthest", "words/routed_farthest"] then .num (2 ^ 27 - 1)
  else if key = "words/peaks" then 1 else if key = "words/h_length" then 17 else 0
def layers (n : ℕ) (ranges : ℕ → List Range) : Blank := (List.range n).flatMap fun i => (ranges i).map fun r => (⟨.weight, i, r.key⟩, r.axes, plain r.key)
def llamaBlank [Reach] : Blank := layers 49 Llama.ranges
def wideBlank : Blank := layers 49 Wide.ranges
def nemotronBlank : Blank := layers 48 fun i => (Nemotron.layerWeights i).map (·.range)
variable (S : Model)
def Model.endsBlank : Blank := [(⟨.weight, 0, "embedding/lines"⟩, [S.word, S.channel], 0), (⟨.weight, 0, "head/lines"⟩, [S.word, S.input], 0)] ++
  ((if S.framed then [(⟨.weight, 0, "head/unused"⟩, [S.word], 0)] else []) ++ ((if S.gained then [(⟨.weight, 0, "model/gain"⟩, [Model.limb 1], 0)] else []) ++ if S.bent then [(⟨.weight, 0, "model/capped"⟩, [Model.limb 1], 0)] else []))
def Model.guardBlank : Blank := [(⟨.guard, 0, "safeguard/words"⟩, [S.line, S.channel], 0), (⟨.guard, 0, "safeguard/steps"⟩, [S.word, S.pattern, Model.state], 0)]
end KL.Ends
