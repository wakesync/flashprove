-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarNaming.lean: the planner's names for the far function. Untrusted. -/
import KL.FarEnds
import KL.Bf16Naming
namespace KL.Far
open Spec Nemotron
def naming (P : Setting) (Z : Bf16.Frame) (B : Seats) : Naming := let N := Bf16.naming Z B.toBatch; let side (key : ℕ) := if key = 0 then "_a" else "_b"
  { name n := if n.key ∈ ["pairs/d", "pairs/b", "pairs/H"] then some (s!"layer{n.layer / 128}/{n.key}{n.layer % 128}", 0) else if n.key = "pairs/gated" then some (s!"layer{n.layer / 128}/pairs/gated_d{n.layer % 128}", 0)
      else if n.key = "sources/bit" then some (s!"layer{n.layer}/heard/bit", 0) else N.name n
    axes := [(keyCard B, "key_card"), (keySlot B, "key_slot"), (Axis.keyspan B.toBatch, "key_span"), (Axis.key, "key_pos"), (octave P.octaves, "piece"), (rung, "rung"), (spare, "spare"), 
      (states P.code.highs, "high_state"), (states 15, "low_state"), (states P.code.ranks, "rank_state"), (states 12, "power_state"), (Bf16.word 16, "word16")] ++ (List.range P.pushes).map (fun j => (label P j, "label")) ++
      [0, 10].flatMap (fun k => [(high k, "high" ++ side k), (low k, "low" ++ side k), (up P k, (if P.total then "up" else "rank") ++ side k), (down k, "down" ++ side k)]) ++ N.axes }
def Whole.naming (X : Whole) : Naming := let N := X.S.naming (Far.naming X.K X.Z X.B); { N with axes := (X.line, "piece_span pos") :: N.axes }
end KL.Far
