-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuLean.lean: the families in the classes with -b (functions/menu/classes.py, LEANER). -/
import KL.MenuParts
import KL.MenuIntsBody
import KL.HybridBody
namespace KL.Menu
open Spec
attribute [local instance] Depth.reach
variable [Depth] (D : Llama.Dial)
/-- The weights on groups of neurons, after so many other indices. -/
def grouped (half : String) (k top : ℕ) (words : List String) : List (String × ℕ × ℕ) := [(half ++ "gate", k, top), (half ++ "up", k, top), (half ++ "down", k + 1, top)] ++
  (["silu", "times", "gates", "grain", "farthest", "curve", "half_silu"] ++ words).map ("words/" ++ half ++ ·, 0, top)
def intsParts : Parts := (@Sized.family _ D _).placing ⟨false, [], 16, "mask/dense", [(⟨127, 16⟩, ⟨63, 16⟩), (⟨127, 39⟩, ⟨63, 39⟩)], ("mask/routed0*", 0, 63) :: grouped "" 0 255 ["counts"] ++ grouped "routed_" 1 63 ["counts"], fun _ => none⟩
def superParts : Parts := let n := 8192 / Depth.grain * Depth.grain - 1; Super.Hybrid.family.placing ⟨false, [], 97, "", [(⟨15, 8⟩, ⟨7, 8⟩), (⟨16127, 24⟩, ⟨n, 24⟩), (⟨16383, 25⟩, ⟨8191, 25⟩)],
  ["mask/group*", "x", "x_bias", "x_taps", "bc", "bc_bias", "bc_taps", "z", "z_scale", "step", "step_scale", "step_bias", "rate", "skip", "floor"].map (·, 0, 7) ++
  [("out", 1, 7), ("wide_out", 1, 7), ("mask/m0*", 0, n), ("up", 2, n), ("grade", 2, n), ("down", 4, n), ("mask/s0*", 0, 8191), ("shared_up", 0, 8191), ("shared_down", 1, 8191)], fun _ => none⟩
def ints : Family := (@Sized.family _ D _).inParts (intsParts D) ["mask/routed0"] [(Parts.part, "n0"), (Parts.group, "n0_groups"), (⟨63, 16⟩, "routed0 routed0_groups"), (⟨63, 39⟩, "routed0 routed0_groups")]
def leaner : Family := Super.Hybrid.family.inParts superParts ["mask/s0"] [(⟨8191, 25⟩, "s0 s0_groups s1 s2")]
/-- A cell may lose picks and neurons, so picks go in a second step. -/
def pickParts : Parts := let p := [Depth.picks.2 - 1].erase 31; leaner.placing ⟨false, [], 97, "", p.map fun p => (⟨31, 23⟩, ⟨p, 23⟩), p.map ("mask/pick*", 0, ·), fun _ => none⟩
def super : Family := leaner.inParts pickParts [] []
end KL.Menu
