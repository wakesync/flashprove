-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuShapes.lean: least shapes of a frame's families. -/
import KL.MenuBody
import KL.SuperBody
namespace KL.Menu
open Spec
/-- By layer: the kinds that are on, the live entries of masked axes, and words that suit matrices of zeros. Layer 0 has the family and the model's own axes. -/
structure Shape where
  (on : ℕ → List String) (live : ℕ → List (String × ℕ)) (words : ℕ → List (String × ℤ))
namespace Shape
def count (s : Shape) (m : Mask) : ℕ := ((s.live m.layer).lookup (m.key.drop 5).toString).getD 0
def isOn (s : Shape) (i : ℕ) (key : String) : Bool := (key.drop 5).toString ∈ s.on i
def Has [Depth] (s : Shape) (fs : List Family) (w : Tensors) : Prop :=
  (∀ m ∈ masks fs, ∀ j ≤ m.axis.top, w m.layer m.name.key [j] = if j < s.count m then 1 else 0) ∧ ∀ i ≤ layers, ∀ k ∈ switches fs i, w i k [0] = if s.isOn i k then 1 else 0
def upTo (depth : ℕ) (family : String) (kinds : ℕ → List String) (i : ℕ) : List String := if depth < i then ["all/identity"] else (if i = 0 then ["family"] else kinds (i - 1)).map (family ++ ·)
def hybrid (width : ℕ) (_ : ℕ) : List (String × ℤ) := [("model/wide", width.sqrt + 1), ("model/half_root", width.sqrt / 2), ("model/super/start_count", width), ("model/super/group_epsilon", 2 ^ 20)]
def small : Shape := ⟨upTo 1 "super/" fun _ => ["layer", "through", "attention"], fun _ => [("d0", 512), ("head_byte", 3), ("query0", 4), ("key_head", 1)], hybrid 512⟩
def intsWords : List (String × ℤ) := [("words/q_length", 11), ("words/k_length", 11)] ++ ["", "routed_"].flatMap (fun h => [("times", 5), ("gates", 16), ("grain", 1), ("farthest", 2 ^ 27 - 1)].map fun q => ("words/" ++ h ++ q.1, q.2)) ++
    [("outer_eps", 2 ^ 40), ("inner_eps", 2 ^ 40), ("longest", 2 ^ 29 - 1), ("middle", 2 ^ 24 * 221328), ("peak", 128), ("root", 1), ("cap", 2 ^ 37), ("often", 512)].flatMap fun q => ["ints/" ++ q.1, "ints/" ++ q.1 ++ "/low", "first words/" ++ q.1].map (·, q.2)
def wideWords : List (String × ℤ) := [("from wide/words/rule", 3)] ++ ((("words/peaks", 1) :: ("words/routed_peaks", 1) :: intsWords.take 10).map fun q => ("wide/" ++ q.1, q.2)) ++
    [("outer_eps", 2 ^ 40), ("inner_eps", 2 ^ 40), ("longest", 2 ^ 39), ("middle", 2 ^ 42), ("peak", 128), ("root", 1), ("still", 1), ("often", 512), ("head_sum", 2 ^ 22), ("heads_root", 64), ("dense_root", 128), ("h_length", 128)].flatMap fun q =>
      ["wide/ints/" ++ q.1, "wide/ints/" ++ q.1 ++ "/low", "first wide/words/" ++ q.1].map (·, q.2)
/-- Untrusted: words that suit matrices of zeros at this width. -/
def suited (family : String) (width l : ℕ) : List (String × ℤ) := let own (h : String) (q : String × ℤ) := [h ++ "ints/" ++ q.1, h ++ "ints/" ++ q.1 ++ "/low", "first " ++ h ++ "words/" ++ q.1].map (·, q.2)
  if family = "super/family" then hybrid width l else (hybrid width l).take 2 ++ if family = "ints/family" then own "" ("middle", 2 ^ 24 * (221186 + 2 * width.sqrt)) ++ intsWords
  else [("from wide/words/last", (width : ℤ) / 512 - 1), ("from wide/live/last", width - 32)] ++ [("heads_root", 128), ("dense_root", 182), ("h_length", 182)].flatMap (own "wide/") ++ wideWords
/-- A small one of each family. -/
def tiny (family : String) (depth : ℕ) : Shape := if family = "super" then { small with on := upTo depth "super/" fun _ => ["layer", "through", "attention"] } else
  ⟨upTo depth (family ++ "/") fun _ => ["block", "plain"], fun i => [("d0", 512), ("head_byte", 1)] ++ (if family = "ints" then [("query", 1), ("head0", 4)] else [("wide_head0", 2)]) ++
    if depth < i then [] else if family = "ints" then [("dense", 1), ("dense_groups", 1)] else [("wide/dense", 1), ("wide/dense_groups", 1)], suited (family ++ "/family") 512⟩
/-- Every fourth layer is far. -/
def reaching (s : Shape) : Shape := { s with on i := s.on i ++ if i = 0 ∨ "all/identity" ∈ s.on i then [] else [if i % 4 = 0 then "ints/far" else "ints/near"], words i := ("words/warm", 2048) :: ("words/q_length", 12) :: s.words i }
def least' [Depth] (family : String) (depth : ℕ) : Shape := if Depth.far ∧ family = "ints" then (tiny family depth).reaching else tiny family depth
def least [Depth] : Shape := if Depth.super then small else least' (if Depth.ints then "ints" else "wide") 1
/-- The least of each family, in one layer and in two. -/
def usual (P : Depth) : List Shape := ([("ints", P.ints), ("super", P.super), ("wide", P.broad)].filter (·.2)).flatMap fun q => [least' q.1 1, least' q.1 2].take layers
end Shape
end KL.Menu
