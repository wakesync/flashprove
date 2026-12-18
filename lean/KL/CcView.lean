-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcView.lean: the families of a frame in the words of specs (statement/views.py). Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.CcLever
import KL.NarrowRun
namespace KL.Menu.Views
attribute [-instance] Spec.Reach.short
attribute [local instance] Menu.Depth.reach
open Spec Narrow Levers
open Dsl (Value)
open Dsl.Value (format)
instance {n} : OfNat View n := ⟨.atom (.int n)⟩
instance : Coe String View := ⟨(.atom <| .word ·)⟩
instance : Coe Value View := ⟨.atom⟩
/-- A value that can't be public. -/
def hidden : View := .free fun _ s _ path => if s = .secret then .ok [] else refuse path "only private is offered"
/-- Of two masks, how many ones the first has. -/
inductive Split | inner (key : String) (grain : ℕ) | outer (key : String) | parts
/-- The fewest parts of up to 64 groups. -/
def partsOf (n : ℕ) : ℕ := ([1, 2, 3, 4].find? fun p => p ∣ n ∧ n / p ≤ 64).getD 0
def Split.first (up : Value) (n : ℕ) : Split → ℕ | inner key grain => n / ((up.field key).number / grain) | outer key => (up.field key).number | parts => partsOf n
/-- Untrusted: the ones of the masks. -/
def countsOf (S : Spot) (x : Split) (up s : Value) : List ℤ := let n := s.items.length / ((S.axes.headD []).map fun a => a.2.elim (a.1.top + 1) (·.grain)).prod
  match S.counted with | [] => [1] | [_] => [n] | _ => let a := x.first up n; [a, (n / a : ℕ)]
def shapeOf (S : Spot) (live : Var × Option Mask → ℕ) : List ℕ := S.axes.map (·.map live |>.prod) ++ if S.keys.length = 1 then [] else [S.keys.length]
@[noinline] def rebuilt (shape : List ℕ) (a : Array ℤ) : Value := .array shape fun l => a.getD (Spot.place shape l) 0
variable [Depth] (K : Kit)
omit [Depth] in
def formed (S : Spot) : Bool := S.vars.Nodup ∧ ∀ a ∈ S.axes.flatten, ∀ m ∈ a.2, m.axis = a.1 ∧ 0 < m.grain ∧ a.1.top < 2 ^ 16
/-- The value of a pin. -/
def valueOf (S : Spot) (x : Option Split) (up s : Value) (path : String) : Tried (List ℤ) := let among (n : ℤ) := S.least ≤ n ∧ n ≤ S.most; let no : Tried (List ℤ) := refuse path s!"offered: private, or numbers from {S.least} to {S.most} on public sizes"
  match s, x with
  | .int n, _ => if formed S ∧ among n ∧ |n| ≤ 2 ^ 126 then .ok (.replicate (max 1 S.counted.length) 0 ++ [n]) else .error (¬(x.isNone ∧ S.under ≠ []), s!"{path}: {n} isn't offered; offered: {S.least} to {S.most}")
  | .list _, some x => let c := countsOf S x up s; let v := c ++ s.flat
    if (formed S ∧ c.length = max 1 S.counted.length ∧ ∀ n ∈ c, 0 < n) ∧ (∀ a ∈ S.axes.flatten, S.live v a ≤ a.1.top + 1 ∧ ∀ m ∈ a.2, ∃ q ∈ S.counted.zip v, grains q.1 = grains m ∧ S.live v a = m.grain * q.2) ∧
      (∀ n ∈ s.flat, among n) ∧ s = rebuilt (shapeOf S (S.live v)) s.flat.toArray then .ok v else no
  | .word _, _ => Narrow.apart path s!"{s.gist} isn't offered" | _, _ => no
/-- **A field that is private, or held by equality**: one number or, with a split, an array. The masks in lead aren't empty then. -/
def pinned (p : Place) (x : Option Split := none) (lead : List Mask := []) (laid : Value → Value := id) : View := let S := Thunk.mk fun _ => spotAt K p
  .free fun up s g path => if s = .secret then .ok [] else S.get.elim (refuse path "no place") fun S => (valueOf S x up (laid s) path).map fun v => lead.map (fun m => .off (g ++ [((bits m).at 0).not])) ++ [.lever "pin" p g v]
def arrayed (p : Place) (lead : List Mask := []) : View := pinned K p (some .parts) lead
omit [Depth] in
/-- A gate's scale s stands as 96 / s - 1. -/
def often : Value → Value := .rewrite fun | .int n => .int (if 0 < n ∧ n ∣ 96 then 96 / n - 1 else -1) | x => x
def scaled (p : Place) (lead : List Mask := []) : View := pinned K p (some .parts) lead often
def counting (k : ℕ) (ms : List Mask) : Count := let e := size k ms
  ⟨e, e.unit, k * (ms.map (·.axis.top + 1)).prod, match ms with | [m] => some (bits m).at | _ => none, fun n => match ms with
    | [a, b] => (List.range' 1 (a.coarse.top + 1)).any fun p => p ∣ n / e.unit ∧ n / e.unit / p ≤ b.coarse.top + 1 | _ => true⟩
def count (k : ℕ) (ms : List Mask) : View := .count (counting k ms)
def used : View := .free fun _ s g path => match s with
  | .secret => .ok [] | .word "all" => .ok [.lever "tokens" ⟨0, "model/head"⟩ g [tokens]]
  | .int n => if 0 < n ∧ n < tokens then .ok [.lever "tokens" ⟨0, "model/head"⟩ g [n]] else refuse path "offered: all, fewer than vocab, or private" | _ => refuse path "offered: all, a number or private"
def embedding (norm : View) : View := .node "Embedding" [("weights", Value.node "range" [("low", .int (-4227200)), ("high", .int 4226943)]), ("norm", norm)]
def ends : List (String × View) := [("vocab", Value.int tokens), ("used_tokens", used), ("d_model", count 1 [wide]), ("context", Value.int Depth.context)]
def places (F kind : String) (place : ℕ → View) : List (Narrow.Word × View) := (List.range layers).map fun i => (switch F (i + 1) kind, place (i + 1))
def mixing : List (String × View) := [("pv_shift", Value.int (40 + Reach.more : ℕ)), ("min_reciprocal", Value.int (if Reach.long then 18 else 0))]
/-- Past a chunk, keys are weighed by blocks. -/
def blockwise (curve : Value) (own : String) (more : List (String × Value)) : Value :=
  if Depth.far then .node "blockwise" ([("curve", curve), ("chunk", .int 8192), ("block", .int 2048), ("own_chunk", .word own)] ++ more ++ [("rescale_bits", .int 22), ("guard_bits", .int 5)]) else curve
def head (input : String) : View := .node "Head" [("input", input), ("weights", format "int" 15), ("scale", pinned K ⟨0, "model/gain"⟩), ("shift", 11), ("max_logit", 2078277632)]
variable (i : ℕ)

/-! ## int_transformer -/
namespace Ints
open Sized (queryMask headMask denseMask groupMask expertMask)
def at' (key : String) : Place := ⟨i, (if i = 0 then "start/ints/" else "ints/") ++ key⟩
omit [Depth] in
section
def clamped (bits top : ℕ) : Value := .node "clamped" [("bits", .int bits), ("saturating_bits", .int top), ("flag", .word "none")]
def coded : Value := .node "CodedLinear" [("weights", format "int" 8), ("max_sum", .int 7900000), ("nonlinearity_bound", .word "none")]
def linear (bits : ℕ) : Value := .node "Linear" [("weights", format "int" bits)]
def steps : Value := .list ([[3, 15], [1, 16], [1, 16], [1, 16], [1, 17], [1, 17], [1, 18], [1, 18], [1, 18], [1, 18], [1, 19], [1, 19]].map .nats)
def louder : Value → Value
  | .int a => .int (2 ^ 31 * a) | .list [.word "by_pair", x] => if ∀ p ∈ Finset.range 64, (x.entry [p]).integer = 2 ^ 31 * (((x.entry [0]).integer / 2 ^ 31).toNat : ℤ) then .secret else x | _ => .secret
def power : Value := .node "exp16" [("shift", .int 17)]
def late : Value := .node "log_position" [("scale", .atom (.real { mantissa := 1, exponent := -1 })), ("floor", .int 8192), ("offset", .int 1)]
def heat : View := .once "heats" (.cases [(heats, late), (heats.not, "none")])
def chunked : Value := .node "chunked" [("length", .int 8192)]
end
def outer : View := .node "RMSNorm" [("eps", pinned K (at' i "outer_eps")), ("target_norm", 110592), ("shift", Value.int (if i = 0 then 24 else 37)), ("out", clamped 14 4), ("code", "code11x3"), ("residual_gain", pinned K (at' i "gain"))]
def inner : View := .node "RMSNorm" [("eps", pinned K (at' i "inner_eps")), ("target_norm", 122880), ("shift", 29), ("out", clamped 14 5), ("code", "code11x2"), ("residual_gain", "none")]
def rope (period : Value) : View := .once "angles" <| .node "RoPE" [("theta", "none"), ("rotation", arrayed K ⟨0, "model/ints/turn"⟩), ("scaling", "none"), ("amplitude", pinned K ⟨0, "model/ints/amplitude"⟩ (some .parts) [] louder), ("table", "recurrence"), ("period", period)]
def attends (pos temperature mask softmax : View) : View := let byHead key := pinned K (at' i key) (some (.inner "kv_heads" 4))
  .node "Attention" ([("heads", count 1 [queryMask, headMask]), ("kv_heads", count 1 [headMask]), ("head_dim", 128), ("qkv", coded), ("first_kv", format "int" 23), ("pos", pos), ("temperature", temperature), ("mask", mask),
    ("q_scale", byHead "q"), ("k_scale", arrayed K (at' i "k")), ("q_shift", 24), ("k_shift", 24), ("v_shift", 8), ("q_spectral_bound", "implied"), ("k_spectral_bound", "implied"), ("score_scale", pinned K (at' i "boost")),
    ("v", clamped 15 6), ("softmax", softmax), ("pv_scale", byHead "o")] ++ mixing ++ [("out", (linear 10 : View)), ("out_scale", pinned K (at' i "weight")), ("norm", inner K i)])
/-- A layer that sees all chunks doesn't turn. -/
def reaching : View := let x pos heat mask := attends K i pos heat mask (blockwise power "blocks" [("rescale_factors", .ints Reach.Int.halving.weights)])
  .cases [(switch "ints" i "far", x "none" heat "causal"), (switch "ints" i "near", .cases [(turns i, x (rope K (.int 8192)) "none" chunked), ((turns i).not, x "none" heat chunked)])]
def attention : View := if Depth.far then reaching K i else attends K i (.cases [(turns i, rope K (.word "none")), ((turns i).not, "none")]) "none" "causal" power
def closing : List (String × View) := [("residual_scale", pinned K (at' i "keep")), ("norm", outer K i)]
def neurons (half : String) (m : Mask) (last : List (String × View) := [("residual_scale", "none"), ("norm", "none")]) : View := let x key := arrayed K (at' i (half ++ key))
  .node "MLP" ([("hidden", count 128 (raw K.ints m)), ("gated", "true"), ("gate_up", coded), ("gate_scale", scaled K (at' i (half ++ "times"))), ("act", .node "piecewise_bits" [("steps", steps), ("coefs", x "silu")]), ("shift", 22),
    ("down", linear 10), ("down_scale", x "counts")] ++ last)
def experts : View := .node "MoE" ([("experts", count 8 [expertMask]), ("top_k", 1), ("weight", "on_input"), ("router", linear 16), ("gate", Value.node "sigmoid11" [("shift", .int 32)]),
  ("expert", neurons K i "routed_" groupMask), ("shared", neurons K i "" (denseMask i))] ++ closing K i)
def second : View := .cases [(switch "ints" i "plain", neurons K i "" (denseMask i) (closing K i)), (switch "ints" i "experts", experts K i)]
def place : View := .list [attention K i, second K i]
def host : Narrow.Host := ⟨.transformer, switch "ints" 0 "family", places "ints" "block" (place K), ("range_check", ("commit_proof" : View)) :: ends ++ [("embedding", embedding (outer K 0)),
  ("head", .node "Head" [("proj", linear 15), ("max_logit", 2078277632), ("scale", pinned K ⟨0, "model/gain"⟩), ("shift", 11), ("mask_bits", 31)])], [("pos", ["angles"]), ("temperature", ["heats"])]⟩
end Ints

/-! ## int_hybrid -/
namespace Super
omit [Depth] in
section
def at' (key : String) : Place := ⟨i, "super/" ++ key⟩
def on (kind : String) : Narrow.Word := switch "super" i kind
def linear (bytes norm : ℕ) (name := "Linear") : Value := .node name [("weights", format "bytes" bytes), ("ref_row_norm", .int norm)]
def coded (bits bytes norm : ℕ) : Value := .node "CodedLinear" [("input", format "uint" bits), ("bytes", .int bytes), ("weights", format "bytes" 1), ("ref_row_norm", .int norm)]
def norm (eps : View) : View := .node "RMSNorm" [("out", format "uint" 14), ("overflow", "clamp_high_bits"), ("eps", eps)]
def byFormat (high low : View) : View := .cases [(on i "wide", high), (on i "narrow", low)]
end
abbrev own (j : ℕ) : List Mask := mask K.super K.pick j
def keep (key : String) : View := pinned K (at' i (key ++ "_keep"))
def least (key : String) : View := norm (arrayed K (at' i (key ++ "_least")))
def mixes (groups scan : View) : View := let byHead key := pinned K (at' i key) (some (.outer "groups"))
  .node "Mamba2" [("heads", count 1 (own K 1 ++ own K 2)), ("groups", groups), ("head_dim", 64), ("state", 128), ("conv", 4), ("precision", byFormat i "high" "low"), ("in_proj", coded 12 3 3680),
    ("out_high", linear 3 9955842), ("out_low", linear 2 262144), ("act", "silu_tables"), ("dt_scale", byHead "step_scale"), ("gate_scale", byHead "z_scale"), ("state_floor", byHead "floor"),
    ("norm_eps", .once "groups" (pinned K ⟨0, "model/super/group_epsilon"⟩)), ("scan", scan), ("residual_scale", byFormat i (keep K i "wide_out") (keep K i "out")), ("norm", byFormat i (least K i "wide_out") (least K i "out"))]
def mixer : View := if Depth.far then mixes K i 8 "extended" else mixes K i (count 1 (own K 1)) "standard"
def attends (softmax : View) : View := .node "Attention" [("heads", count 1 (own K 3 ++ own K 4)), ("kv_heads", count 1 (own K 4)), ("head_dim", 128), ("q", coded 12 3 3680), ("kv", linear 2 2105344),
  ("qkv_out", Value.list [format "int" 12, format "int" 13, format "int" 15]), ("out", linear 2 262144), ("pos", "none"), ("mask", "causal"), ("softmax", softmax), ("residual_scale", keep K i "o"), ("norm", least K i "o")]
def attention : View := attends K i (blockwise (.word "exp") "whole" [])
def experts : View := .node "MoE" [("experts", count 8 (own K 6)), ("top_k", .count { counting 1 (own K 5) with most := Depth.picks.1 }), ("router", "sigmoid"), ("router_proj", linear 2 260800),
  ("router_scale", arrayed K (at' i "router_scale")), ("selection_bias", "true"), ("normalize", "chosen"), ("weight", "on_output"), ("gain", arrayed K (at' i "expert_scale")), ("latent", 1024),
  ("latent_in", linear 2 23000), ("latent_out", linear 2 131072),
  ("expert", .node "MLP" [("hidden", count 1 (own K 7)), ("act", "relu2_routed"), ("up", .cases [(on i "two_bytes", coded 11 2 979), (on i "three_bytes", coded 11 3 845)]), ("neuron_scale", hidden), ("down", linear 1 4100 "PackedLinear"), ("out_scale", "none")]),
  ("shared", .node "MLP" [("hidden", count 1 (own K 8)), ("act", "relu2_shared"), ("up", coded 12 3 3680), ("neuron_scale", "none"), ("down", linear 2 196608), ("out_scale", arrayed K (at' i "shared_down_scale"))]),
  ("residual_scale", keep K i "shared_down"), ("norm", least K i "shared_down")]
def second : View := .cases [(on i "attention", attention K i), (on i "experts", experts K i)]
def place : View := .cases [(on i "state_space", .list [mixer K i, second K i]), (on i "through", .list [second K i])]
def host : Narrow.Host := ⟨.hybrid, switch "super" 0 "family", places "super" "layer" (place K),
  ends ++ [("embedding", embedding (norm (pinned K ⟨0, "model/super/start_epsilon"⟩))), ("head", head K "codes")], [("norm_eps", ["groups"])]⟩
end Super

/-! ## int_general -/
namespace Wide
open Broad (headMask denseMask groupMask expertMask chosenMask)
omit [Depth] in
section
def at' (key : String) : Place := ⟨i, (if i = 0 then "start/wide/" else "wide/") ++ key⟩
def linear (bits : ℕ) : Value := .node "Linear" [("weights", format "int" bits), ("ref_row_norm", .word "implied")]
def coded (bytes : ℕ) : Value := .node "CodedLinear" [("input", format "int" 11), ("bytes", .int bytes), ("weights", format "int" 8), ("ref_row_norm", .word "implied")]
def rope (j : ℕ) : View := .once s!"angles{j}" <| .node "RoPE" [("rotation", hidden), ("amplitude", hidden), ("table", "recurrence"), ("head_sets", 2)]
/-- A key at this distance loses so much. -/
def loses (g : Gate) (d n : ℕ) : Line := .same g ⟨1, [(lost i).at d]⟩ ⟨n, []⟩
/-- The frame has an eighth row. -/
def ruled (s : Value) : Value := .list ((s.spread [7, 8]).items ++ [.array [8] 0])
end
def one (key : String) : View := pinned K (at' i key)
def norm (name : String) : View := .node "RMSNorm" [("out", format "int" 11), ("overflow", "clamp_high_bits"), ("eps", one K i (name ++ "_eps")), ("min_rms", one K i (name ++ "_floor")), ("residual_gain", if name = "inner" then "none" else one K i "gain")]
def factor (x name : String) (more : List (String × View)) : View := .cases [(switch "wide" i x, .node name (("eps", one K i (x ++ "_eps")) :: ("target", one K i (x ++ "_target")) :: more)), ((switch "wide" i x).not, .node "Scale" [("by", one K i ("plain_" ++ x))])]
def headNorm (x : String) : View := factor K i x "HeadNorm" [("weight", arrayed K (at' i (x ++ "_weights"))), ("norm_groups", arrayed K (at' i (x ++ "_together")))]
def window (g : Gate) (path : String) (a b : ℕ) : Tried := if shortest ≤ a ∧ a ≤ b ∧ b < 32 * Reach.spans then .ok ((if shortest < a then [loses i g (a - 1) 0] else []) ++ [loses i g b beyond.toNat]) else refuse path s!"windows from {shortest} are offered"
def mask : View := let last := 32 * Reach.spans - 1; .free fun _ s g path => if s = .choice (.word "causal") (.node "window" [("length", .upTo shortest last 1)]) then .ok [] else match s with
  | .word "causal" => .ok (if shortest ≤ last then [loses i g last 0] else []) | .node "window" [("length", .int n)] => window i g path n.toNat n.toNat
  | .node "window" [("length", .upTo a b 1)] => window i g path a b | _ => refuse path s!"{s.gist} isn't offered"
def heads : View := count 2 [headMask]
def attention : View := let x key := arrayed K (at' i key)
  .node "Attention" ([("heads", heads), ("kv_heads", heads), ("head_dim", 128), ("qkv", coded 3), ("first_kv", format "int" 23), ("q_norm", headNorm K i "q"), ("k_norm", headNorm K i "k"),
    ("pos", .cases [(still i, "none"), ((picked i).at 0, rope 0), ((picked i).at 1, rope 1)]), ("q_scale", x "q"), ("k_scale", x "k"), ("v_out", format "int" 15), ("pair_mixing", x "join"), ("mask", mask i), ("softmax", "exp"),
    ("pv_scale", x "o")] ++ mixing ++ [("out", (linear 10 : View)), ("out_norm", factor K i "o" "OutNorm" [("stats", linear 10), ("parallel", one K i "aside")]), ("norm", norm K i "inner")])
/-- An empty mask counts as one grain. -/
def atLeast (m : Mask) : View := .count { counting 1 [m] with size := ⟨m.grain, [fromOne m]⟩ }
def router : View := let x key := arrayed K (at' i key) [expertMask]
  .node "Router" [("proj", linear 16), ("max_top_k", 8), ("logit_bias", x "bias"), ("logit_offset", one K i "lift"), ("sigmoid_rank_weight", one K i "by_sigmoid"), ("selection_bias", x "bonus"),
    ("routing_coefs", pinned K (at' i "rule") (some .parts) [] ruled)]
def tiles : View := let x key := arrayed K (at' i key); let y key := arrayed K (at' i ("routed_" ++ key)) [groupMask]; let act v := View.node "piecewise_bits" [("coefs", v)]
  .node "TiledMLP" [("tile", 128), ("dense_tiles", count 1 (raw K.broad (denseMask i))), ("experts", atLeast expertMask), ("expert_tiles", atLeast groupMask),
    ("top_k", .count { size := ⟨1, [switch "wide" i "experts", grains (chosenMask i)]⟩, least := 0, most := 8 }), ("gate_up", coded 2), ("gate_scale", scaled K (at' i "times")), ("expert_gate_scale", scaled K (at' i "routed_times") [groupMask]),
    ("act", act (x "silu")), ("expert_act", act (y "silu")), ("tile_scale", x "loudness"), ("expert_tile_scale", y "loudness"), ("down", linear 10),
    ("out_norm", factor K i "down" "OutNorm" [("stats", linear 8), ("parallel", "none")]), ("router", router K i), ("residual_scale", one K i "keep"), ("norm", norm K i "outer")]
def place : View := .list [attention K i, tiles K i]
def biased : View := .free fun _ s g path => match s with
  | .secret => .ok [] | .int (.ofNat n) => if n < 16 then .ok [.off (g ++ [((bits wide).at n).not]), .off (g ++ [(lastRun.at n).not])] else refuse path "past d_model" | _ => refuse path "offered: a number or private"
def host : Narrow.Host := ⟨.general, switch "wide" 0 "family", places "wide" "block" (place K),
  ends ++ [("embedding", embedding (norm K 0 "outer")), ("bias_block", biased), ("head", head K "values")], [("pos", ["angles0", "angles1"])]⟩
end Wide
def hosts (D : Llama.Dial) : List Narrow.Host := let K := kit D
  (if Depth.ints then [Ints.host K] else []) ++ (if Depth.super then [Super.host K] else []) ++ if Depth.broad then [Wide.host K] else []
end Views
/-- **The lines of a frame's commit program**, from the spec with its files put in. -/
def compile [Depth] (D : Llama.Dial) (spec : Dsl.Spec) : Except String (List Narrow.Line) := Narrow.compile (Views.hosts D) spec.families
end KL.Menu
