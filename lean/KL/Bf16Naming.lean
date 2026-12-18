-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Naming.lean: the planner's names for the exact function's body. Untrusted. -/
import KL.StrictRules
namespace KL.Bf16
open Spec Nemotron
def naming (Z : Frame) (B : Batch) : Naming where
  name n := if n.key = "ends/chosen" then some ("chosen", 0) else if n.key = "ends/clear" then some ("clear", 0) else if n.kind ≠ .weight ∧ n.kind ≠ .long then none
    else if n.key ∈ ["gate", "up", "down", "routed_gate", "routed_up", "routed_down"] then some (s!"layer{n.layer}/mlp/{n.key}", 0)
    else if n.key ∈ ["gain1", "gain2", "q", "k", "v", "o", "router"] then some (s!"layer{n.layer}/rest/{n.key}", 0) else none
  axes := [(B.listed, "listed_span*"), (B.own, "listed_span*"), (Axis.keyspan B, "keyspan"), (Axis.key, "key"), (Axis.tile B, "tile"), (@Axis.tile B.reach _ B, "tile"), (Z.d, "d*"), (Z.head, "h*"), (Z.source, "source"), (Z.neuron, "n*"), (Z.neuron, "dense* n2 n3"),
    (Z.expert, "holder expert"), (Z.expert, "owner expert"), (Z.seat, "seat*"), (Z.turn, "span pos"), (pair, "c1 c2 pair"), (side, "side"), (other, "other"), (trig, "trig"), (half, "half"),
    (number, "number"), (piece, "piece"), (lane, "bit"), (Axis.limb 4, "limb"), (Axis.limb 11, "limb11"), (Axis.limb 12, "limb12")] ++ ((List.range Z.layers).map Z.wide).eraseDups.map (·, "dense* n2 n3") ++ (if Z.bound then [(warmth, "heat"), (portion, "heat_piece")] else []) ++ (if Z.fixes = [] then [] else [(Z.menu, "menu*")]) ++ (if Z.groups then [(Z.group, "group*")] else []) ++ (if Z.fixes = [] ∧ ¬Z.groups ∧ ¬Z.narrow then [] else [(Axis.limb 1, "limb1")]) ++ [108, 24, 152, 28, 20, 12].map fun n => (word n, s!"word{n}")
end KL.Bf16
