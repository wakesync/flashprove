-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The names that the rules of a class (KL.Menu) have for its tensors, words and masks. -/
import Direct.Logic
import Protocol.Shape
import KL.Menu
namespace Readable.Menu
open KL KL.Spec Direct Model
open KL.Menu (Depth)

/-- How a tensor of the rules reads words. -/
inductive Reading
  | flat (name : String) (shape : List ℕ) (swap := false)
  | cycle (name : String) (turns bound grain : ℕ)
  | dealt (name : String) (a b : ℕ)
  | single (names : List String)
  | last (name : String)
def swapped {α} : Bool → List α → List α | true, a :: b :: l => b :: a :: l | _, l => l
def Reading.Holds [Setting] (word : String → ℕ → F) (w : List ℕ → ℤ) : Reading → Prop
  | flat name shape swap => ∀ l, InBox l shape → w l = word name (digits.V (swapped swap (l.zip shape)))
  | cycle name turns bound grain => ∀ i < turns * bound * grain, w [i] = word name (i / grain % bound)
  | dealt name a b => ∀ i < a * b, w [i] = word name (a * (i % b) + i / b)
  | single names => ∀ j < 8, (w [j] : F) = if j = 0 then names.foldr (word · 0 + 2 ^ 48 * ·) 0 else 0
  | last name => ∀ i < 8192, (w [i] : F) = if i / 32 % 16 = 15 then word name (i / 512) else 0

/-- A family's words at a place: arrays by shape, and numbers in one word or two. -/
structure Worded where
  (family lead : String) (arrays : List (List ℕ × List String)) (short long : List String)
def Worded.readings (x : Worded) (place : String) : List (String × Reading) := let name (key : String) := s!"{place}/{x.family}/{key}"
  x.arrays.flatMap (fun q => q.2.map fun key => (x.lead ++ "words/" ++ key, .flat (name key) q.1)) ++
  x.short.flatMap (fun key => [(x.lead ++ "words/" ++ key, .single [name key]), (x.lead ++ "ints/" ++ key, .flat (name key) [1])]) ++
  x.long.flatMap fun key => (x.lead ++ "words/" ++ key, .single [name key ++ "/low", name key ++ "/high"]) ::
    ["/low", "/high"].map fun part => (x.lead ++ "ints/" ++ key ++ part, .flat (name key ++ part) [1])
def intsStart : Worded := ⟨"ints", "", [], ["gain"], ["outer_eps", "longest"]⟩
def wideStart : Worded := ⟨"wide", "wide/", [], ["gain", "outer_floor"], ["outer_eps", "longest"]⟩
def intsLayer : Worded := ⟨"ints", "",
  [([16, 32, 64], ["q"]), ([32, 64], ["k"]), ([16, 32], ["o", "q_reach", "q_length"]), ([32], ["k_reach", "k_length"]),
    ([256], ["curve", "gates", "grain", "times", "counts", "farthest", "half_silu"]), ([256, 3, 43], ["silu"]),
    ([64], ["routed_curve", "routed_gates", "routed_grain", "routed_times", "routed_counts", "routed_farthest", "routed_half_silu"]),
    ([64, 3, 43], ["routed_silu"])],
  ["inner_cap", "boost", "often", "turns", "weight", "cap", "gain", "keep", "peak", "root"],
  ["outer_eps", "longest", "inner_eps", "middle", "end"]⟩
variable [P : Depth]
abbrev longest : ℕ := @Spec.Reach.spans Depth.reach
def wideLayer : Worded := ⟨"wide", "wide/",
  [([64, 2, 64], ["q", "k"]), ([64, 2], ["o", "q_squared", "k_squared", "q_length", "k_length", "q_most", "k_most", "q_reach", "k_reach"]),
    ([64, 2, 64, 2], ["q_together", "k_together"]), ([64, 2, 2, 64], ["q_weights", "k_weights", "q_least", "k_least"]),
    ([256], ["curve", "gates", "grain", "peaks", "times", "farthest", "loudness", "half_silu"]), ([256, 3, 43], ["silu"]),
    ([64], ["routed_curve", "routed_gates", "routed_grain", "routed_peaks", "routed_times", "routed_farthest", "routed_loudness",
      "routed_half_silu"]), ([64, 3, 43], ["routed_silu"]),
    ([64, 2, 2], ["join"]), ([2], ["pick"]), ([8, 8], ["rule"]), ([longest, 64], ["far"]), ([8], ["largest"])],
  ["aside", "often", "still", "inner_cap", "far_most", "flat", "gain", "keep", "lift", "peak", "root", "h_length", "head_sum", "cap",
    "q_factor", "k_factor", "o_factor", "down_factor", "q_root", "k_root", "o_root", "down_root", "plain_q", "plain_k", "plain_o",
    "plain_down", "o_line", "second_o_line", "down_line", "routed_down_line", "loudest", "dense_root", "heads_root", "inner_floor",
    "outer_floor", "by_sigmoid"],
  ["q_eps", "k_eps", "o_eps", "down_eps", "inner_eps", "outer_eps", "q_target", "k_target", "o_target", "down_target", "middle", "end",
    "longest"]⟩
/-- Masks (key, name, bound, grain), each also entry by entry. -/
def maskReadings (l : List (String × String × ℕ × ℕ)) : List (String × Reading) := l.flatMap fun (key, name, bound, grain) =>
  [("mask/" ++ key, .flat s!"mask/{name}" [bound]), ("mask/" ++ key ++ "*", .cycle s!"mask/{name}" 1 bound grain)]
def switchReadings (place : String) (l : List (String × List String)) : List (String × Reading) := l.flatMap fun (family, kinds) =>
  kinds.map fun kind => ("mask/" ++ family ++ "/" ++ kind, .flat s!"mask/{s!"{place}/{family}/{kind}"}" [1])
def modelMasks : List (String × String × ℕ × ℕ) :=
  [("d0", "d0", 16, 512), ("head_byte", "head_byte", 3, 1), ("query", "query", 16, 1), ("head0", "head0", 8, 4),
    ("expert0", "expert0", 16, 4), ("routed0", "routed0_groups", 64, 1), ("group", "group", 8, 1), ("member0", "member0", 8, 2),
    ("key_head", "key_head", 32, 1), ("query0", "query0", 4, 4), ("pick", "pick", Depth.picks.2, 1), ("expert", "expert", 64, 1),
    ("m0", "m0", 8192 / Depth.grain, Depth.grain), ("s0", "s0_groups", 32, 256), ("wide_head0", "wide_head0", 32, 2),
    ("wide_expert", "wide_expert", 32, 8), ("wide_group", "wide_group", 64, 1)]
def layerMasks : List (String × ℕ) :=
  [("bytes", 3), ("dense", 4), ("dense_groups", 64), ("wide/dense", 4), ("wide/dense_groups", 64), ("wide/chosen", 8)]
def kinds : List (String × List String) := [("all", ["identity"]),
  ("ints", ["block", "plain", "experts"] ++ if Depth.far then ["near", "far"] else []),
  ("super", ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]),
  ("wide", ["block", "plain", "experts", "q", "k", "o", "down"])]
/-- Tables of angles, by the indices ahead of the pairs. -/
def turns : List (String × List ℕ) := [("", [32 * longest]), ("within_", [32]), ("span_", [longest]), ("step_", [])]
def modelNumbers : List String := ["gain", "turn", "wide", "half_root", "head_cap", "super/group_epsilon", "super/start_count",
  "super/start_epsilon/low", "super/start_epsilon/high"] ++ if Depth.far then ["ints/heats"] else []
def modelReadings : List (String × Reading) := maskReadings modelMasks ++
  switchReadings "start" (["ints", "super", "wide"].map (·, ["family"])) ++ intsStart.readings "start" ++
  modelNumbers.map (fun key => ("model/" ++ key, .flat ("model/" ++ key) [1])) ++
  turns.flatMap (fun (key, on) => ["cos", "sin"].flatMap fun part =>
    [("words/" ++ key ++ part, .flat s!"model/{"ints"}/{key}{part}" (on ++ [64])),
      ("wide/words/" ++ key ++ part, .flat s!"model/{"wide"}/{key}{part}" (on ++ [2, 2, 64]) (on ≠ []))]) ++
  ("live/experts", .cycle "mask/expert0" 8 16 4) :: if Depth.far then [("words/warm", .flat "model/ints/warm" [32])] else
    wideStart.readings "start" ++ [("wide/words/roots", .flat "model/wide/root" [2]),
      ("wide/words/last", .flat "model/wide/last" [16]), ("wide/live/last", .last "model/wide/last")]
def layerReadings (layer : String) : List (String × Reading) :=
  maskReadings (layerMasks.map fun (key, bound) => (key, s!"{layer}/{key}", bound, 1)) ++ switchReadings layer kinds ++
  intsLayer.readings layer ++ if Depth.far then [] else
    wideLayer.readings layer ++ ["bias", "bonus"].map fun key => ("wide/words/" ++ key, .dealt s!"{layer}/{"wide"}/{key}" 32 8)
/-- **The tensors w have the words.** -/
structure HasWording [Setting] (word : String → ℕ → F) (w : Tensors) : Prop where
  model : ∀ q ∈ modelReadings, q.2.Holds word (w 0 q.1)
  layer : ∀ i < KL.Menu.layers, ∀ q ∈ layerReadings s!"layer{i}", q.2.Holds word (w (i + 1) q.1)

/-! ## Weights, with the numbers of axes in each index -/
omit P
def cutsOf (l : List (List String × List ℕ)) (swap := false) : List (String × List ℕ × Bool) := l.flatMap fun q => q.1.map (·, q.2, swap)
def intsCuts := cutsOf [(["q"], [1, 3, 1, 2, 1, 6]), (["k", "v"], [3, 1, 2, 1, 6]), (["first_k", "first_v"], [3, 1, 2]),
  (["o"], [6, 1, 3, 1, 2]), (["gate", "up"], [2, 2, 1, 6]), (["down"], [6, 2, 2]), (["router"], [3, 6]),
  (["routed_gate", "routed_up"], [3, 2, 2, 1, 6]), (["routed_down"], [3, 6, 2, 2])]
/-- Experts are dealt to the cards. -/
def wideCuts := cutsOf [(["q"], [3, 1, 1, 2, 1, 6]), (["k", "v"], [2, 1, 1, 2, 1, 6]), (["first_k", "first_v"], [2, 1, 1, 2]),
  (["o", "second_o"], [6, 3, 1, 1, 2]), (["gate", "up"], [2, 2, 1, 6]), (["down", "second_down"], [6, 2, 2])] ++
  cutsOf [(["router"], [2, 6]), (["routed_gate", "routed_up"], [2, 1, 2, 1, 6]), (["routed_down"], [2, 6, 1, 2])] true
def superCuts := cutsOf [(["x", "z"], [1, 2, 2, 1, 6]), (["x_taps"], [1, 2, 2, 1]), (["x_bias", "z_scale"], [1, 2, 2]),
  (["bc"], [1, 1, 3, 1, 6]), (["bc_taps"], [1, 1, 3, 1]), (["bc_bias"], [1, 1, 3]), (["step"], [1, 2, 1, 6]),
  (["step_scale", "step_bias", "rate", "skip", "floor"], [1, 2]), (["q"], [2, 1, 2, 1, 6]), (["k", "v"], [1, 2, 6]),
  (["o"], [6, 2, 1, 2]), (["router"], [1, 1, 6]), (["router_scale", "bonus", "expert_scale"], [1, 1]),
  (["latent", "routed_out"], [6, 6]), (["grade"], [1, 1, 4]), (["down"], [1, 1, 1, 4, 4]), (["up"], [1, 1, 4, 1, 6]),
  (["shared_up"], [4, 1, 6]), (["shared_down"], [6, 4]), (["shared_down_scale"], [6]), (["out", "wide_out"], [6, 1, 2, 2]),
  (["o_keep", "o_least", "shared_down_keep", "shared_down_least", "out_keep", "out_least", "wide_out_keep", "wide_out_least"], [1])]
def endCuts := cutsOf [(["embedding/lines"], [5, 6]), (["head/lines"], [5, 7]), (["head/unused"], [5])]
/-- The hybrid family's layers count from 257. -/
def families : List (String × String × ℕ × List (String × List ℕ × Bool)) :=
  [("ints", "", 1, intsCuts), ("super", "", 257, superCuts), ("wide", "wide/", 1, wideCuts)]
def bookings (layers : ℕ) : List (String × Nm × List ℕ × Bool) := endCuts.map (fun q => (q.1, ⟨.weight, 0, q.1⟩, q.2)) ++
  (List.range layers).flatMap fun i => families.flatMap fun (family, lead, first, l) =>
    l.map fun q => (s!"{s!"layer{i}"}/{family}/{q.1}", ⟨.weight, i + first, lead ++ q.1⟩, q.2)
def groupsOf (cut : List ℕ × Bool) (axes : Axes) : List Axes := cut.1.splitLengths (swapped cut.2 axes)
/-- A declared tensor's name in the rules, and its axes, with their masks, index by index. -/
def Books (layers : ℕ) (shapes : List Shape) (name : String) (n : Nm) (g : List Axes) : Prop :=
  ∃ x ∈ shapes, ∃ cut, x.name = name ∧ (name, n, cut) ∈ bookings layers ∧ g = groupsOf cut (x.rows ++ x.columns)
theorem booked_layer {layers i family lead first l key cut} (lt : i < layers) (a : (family, lead, first, l) ∈ families)
    (b : (key, cut) ∈ l) : (s!"{s!"layer{i}"}/{family}/{key}", ⟨.weight, i + first, lead ++ key⟩, cut) ∈ bookings layers :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, List.mem_flatMap.2 ⟨_, a, List.mem_map_of_mem b⟩⟩)
theorem booked_end {layers key cut} (b : (key, cut) ∈ endCuts) : (key, ⟨.weight, 0, key⟩, cut) ∈ bookings layers :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun q : String × _ => (q.1, (⟨.weight, 0, q.1⟩ : Nm), q.2)) b)
namespace Worded
variable {x : Worded} {place key : String}
theorem array {shape keys} (a : (shape, keys) ∈ x.arrays) (b : key ∈ keys) :
    (x.lead ++ "words/" ++ key, .flat s!"{place}/{x.family}/{key}" shape) ∈ x.readings place :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, a, List.mem_map_of_mem b⟩))
theorem one (b : key ∈ x.short) : let name := s!"{place}/{x.family}/{key}"
    [(x.lead ++ "words/" ++ key, .single [name]), (x.lead ++ "ints/" ++ key, .flat name [1])] ⊆ x.readings place :=
  fun _ m => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, b, m⟩))
theorem two (b : key ∈ x.long) : let name := s!"{place}/{x.family}/{key}"
    [(x.lead ++ "words/" ++ key, .single [name ++ "/low", name ++ "/high"]), (x.lead ++ "ints/" ++ key ++ "/low", .flat (name ++ "/low") [1]),
      (x.lead ++ "ints/" ++ key ++ "/high", .flat (name ++ "/high") [1])] ⊆ x.readings place :=
  fun _ m => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, b, m⟩)
end Worded
end Readable.Menu
