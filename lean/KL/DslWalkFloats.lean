-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkFloats.lean: from a model block in bf16 to its frame. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslCovers
import KL.Computing
namespace KL.Dsl
open Ends Value Walk
open Says.Fix (Row)
/-- A key's line-up without plans, widths and the cut of the vocabulary. -/
def _root_.KL.Ends.Lineup.stripped : Lineup → Lineup
  | .exact Z b e _ => .exact Z (b * e) 1 0 | .far Z b e .. => .far Z (b * e) 1 0 { g := 0 } | .hybrid Z S b e _ => .hybrid Z S (b * e) 1 0 | U => U.computing

/-- A frame, the sizes of further kinds, whether scores are rounded, and the vocabulary. -/
structure Floats where
  Z : Bf16.Frame
  mix : Option Bf16.Mix.Sizes
  (long : Bool) (vocab : ℕ)
namespace Floats
variable (F : Floats)
/-- **The line-up.** -/
def lineup : Lineup := let b := F.vocab / 256
  if F.long then .far F.Z b 1 0 { g := 0 } else F.mix.elim (.exact F.Z b 1 0) (.hybrid F.Z · b 1 0)

/-! ## What the frame serves, in the words of a spec. Weights read as a member at the bounds; with loose, the sizes are those of members that can be laid. -/
def decimal (d : StatementLanguage.Decimal) : Value := .atom (.real ⟨d.negative, d.mantissa, d.exponent, d.normal⟩)
def nat (n : ℕ) : Value := .int n
def none : Value := .word "none"
def scaling : StatementLanguage.RotaryScaling → Value
  | .llama3 k low high n => .node "llama3" [("factor", decimal k), ("low_freq_factor", decimal low), ("high_freq_factor", decimal high), ("original_context", nat n)] | _ => none
def position (r : Row) : Value := match r.position with
  | .rotary base _ _ _ _ s => .node "RoPE" [("theta", decimal base), ("scaling", scaling s), ("period", if F.Z.bound then nat F.Z.turns else none)] | _ => none
def temperature (rounding : String) : Option StatementLanguage.QueryFactor → Value
  | some ⟨.value d, step, offset, _, _, _⟩ => .node "log_position" [("scale", decimal d), ("floor", nat step), ("offset", nat offset), ("rounding", .word rounding)] | _ => none
/-- The rows that have these words. -/
def worded (r : Row) : Bool := (r.head = 128 ∧ r.boost = 1) ∧ r.position matches .none | .rotary _ _ 128 128 _ .none | .rotary _ _ 128 128 _ (.llama3 ..)
/-- The numbers of key heads that weights may have, and the heads beside them. -/
def keys : List ℕ := if ¬F.Z.groups then [F.Z.sources] else if F.Z.keyHeads = [] then List.range' 1 (min F.Z.heads F.Z.sources) else F.Z.keyHeads
def heads (k : ℕ) : ℕ := if F.Z.groups then F.Z.heads / k * k else F.Z.heads
variable (loose : Bool)
def sized (n : ℕ) : Value := if loose then .upTo 1 n 1 else nat n
def attention (k : ℕ) (pos heat scale mask : Value) : Value := let Z := F.Z
  .node "Attention" [("heads", if loose then .upTo 1 Z.heads 1 else nat (F.heads k)), ("kv_heads", if loose ∧ Z.groups then .size "K" 1 Z.sources 1 else sized loose k), ("head_dim", nat 128), ("pos", pos), ("temperature", heat), ("scale", scale),
    ("mask", mask), ("kv_map", if Z.groups then .word "grouped" else .secret)]
def takes (i j : ℕ) : Bool := F.Z.pinAt i 1 = 0 ∨ (F.Z.pinAt i 1).testBit j
def attentions (k i : ℕ) : List Value := let Z := F.Z; let causal := Value.word "causal"; let standard := Value.word "standard"
  if Z.isFar i then [F.attention loose k none (temperature "apart" (Z.late 1)) standard causal] else if Z.fixes = [] then [F.attention loose k .secret .secret .secret causal] else
  (Z.rows.zipIdx.filter (F.takes i ·.2)).map fun r => F.attention loose k (F.position r.1) (temperature "joint" r.1.factor) standard (if Z.bound then .node "chunked" [("length", nat Z.turns)] else causal)
def norm (eps dim : Value) : Value := .node "RMSNorm" [("eps", eps), ("dim", dim)]
def gated (n : ℕ) : Value := .node "MLP" [("hidden", sized loose n), ("act", .word "silu"), ("gated", flag true)]
def squared (n : ℕ) : Value := .node "MLP" [("hidden", sized loose n), ("act", .node "relu2" [("min_step_bits", nat 20), ("clamp_bits", nat 15)]), ("gated", flag false)]
def single (chosen : Bool) : Value := .node "MoE" [("experts", sized loose F.Z.experts), ("top_k", nat 1), ("router", .word "sigmoid"), ("selection_bias", flag false),
  ("normalize", .word (if chosen then "unit" else "none")), ("weight", .word "on_input"), ("latent", none), ("gain", none), ("shared_gain", none), ("input_gains", none),
  ("expert", gated loose F.Z.neurons), ("shared", gated loose F.Z.neurons)]
def mamba (S : Bf16.Mix.Sizes) : Value := .node "Mamba2" [("heads", nat S.heads), ("groups", nat S.groups), ("head_dim", nat 64), ("state", nat 128), ("conv", nat 4), ("bc_bits", nat 14),
  ("dt_clamp", Value.ints [-40, 32768]), ("decay_cutoff", nat 24), ("gate_grid_bits", nat 29), ("norm", norm .secret (.word "width"))]
def many (low high : ℕ) (S : Bf16.Mix.Sizes) : Value := .node "MoE" [("experts", sized loose S.pool), ("top_k", .upTo (max low 1) (if 0 < high ∧ high < S.chosen then high else S.chosen) 1), ("router", .word "sigmoid_lut"),
  ("selection_bias", flag true), ("normalize", .word "chosen"), ("weight", .word "on_output"), ("latent", nat S.latent), ("gain", .secret), ("shared_gain", .secret), ("input_gains", .word "separate"),
  ("expert", squared loose S.picked), ("shared", squared loose S.shared)]
/-- Layer i has Mamba2 (0), attention (1), gated neurons (2) or latent experts (3). -/
def has (i kind : ℕ) : Bool := (if F.mix.isSome then F.Z.kind i else 6).testBit kind
/-- The bound on latent experts that the text names. -/
def latent : ℕ := if ∃ i < F.Z.layers, F.has i 3 then F.mix.elim 0 (·.pool) else 0
def mixers (k i : ℕ) : List Value := (if F.has i 1 then F.attentions loose k i else []) ++ if F.has i 0 then F.mix.toList.map mamba else []
/-- What may follow the mixer. -/
def halves (i : ℕ) : List (List Value) := let x := F.Z.pinAt i; let mlp := gated loose (2 * F.Z.neurons)
  (if ¬F.has i 2 then [] else if F.Z.hidden i ≠ 0 then [[gated loose (F.Z.hidden i)]] else
    (if x 0 = 0 then [] else if F.Z.routers then [[mlp]] else [F.single loose true] :: if loose then [[mlp]] else []) ++ if x 0 = 1 then [] else [[F.single loose false]]) ++
  (if F.has i 3 then F.mix.toList.map ([many loose (x 2) (x 3) ·]) else []) ++ if loose ∧ F.mix.isSome ∨ ¬F.has i 2 ∧ ¬F.has i 3 then [[]] else []
/-- **The forms of layer i**, with k key heads. -/
def forms (k i : ℕ) : List Value := (F.mixers loose k i).flatMap fun a => (F.halves loose i).map (.list <| a :: ·)
def context : ℕ := if F.long then 16 * F.Z.turns else if F.Z.bound then F.Z.turns - 1 else F.Z.turns
def width : Value := if F.Z.narrow then .size "W" (max F.Z.least 1) F.Z.width 1 else sized loose F.Z.width
def epsilon : Value := if F.Z.epsilon = 0 then .once "eps" .secret else nat F.Z.epsilon
/-- **The model's other fields.** -/
def fields : List (String × Value) := [("vocab", nat F.vocab), ("used_tokens", if F.Z.used = 0 then .secret else if F.Z.used = F.vocab then .word "all" else nat F.Z.used), ("d_model", F.width loose), ("context", nat F.context),
  ("softmax", .word (if F.long then "rounded_scores" else "exact_scores")), ("norm", if F.Z.narrow then norm F.epsilon (.word "width") else norm .secret .secret)]
/-- Pins stand where they have rules, and leave something open. -/
def tidy : Prop := let Z := F.Z
  ((Z.epsilon ≠ 0 ∨ Z.least ≠ 0 → Z.narrow) ∧ (Z.keyHeads ≠ [] → Z.groups) ∧ (Z.groups → ∀ k ∈ F.keys, k ≤ Z.heads) ∧ (Z.fixes ≠ [] → Z.rows ≠ [])) ∧ ∀ i < Z.layers, (Z.pinAt i 0 < 2 → Z.hidden i = 0) ∧
    (Z.pinAt i 1 ≠ 0 → (¬Z.isFar i ∧ Z.fixes ≠ []) ∧ ∃ j < Z.rows.length, (Z.pinAt i 1).testBit j) ∧ (F.has i 0 ∨ F.has i 1) ∧ (∀ S ∈ F.mix, Z.pinAt i 2 ≤ S.chosen) ∧ (0 < Z.pinAt i 3 → Z.pinAt i 2 ≤ Z.pinAt i 3)
instance : Decidable F.tidy := by unfold tidy; infer_instance
/-- What the rules take. -/
def limits : List (Bool × String × String) := let Z := F.Z; let mix (f : Bf16.Mix.Sizes → Bool) := F.mix.all f
  [(0 < F.vocab ∧ 256 ∣ F.vocab ∧ F.vocab ≤ 2 ^ 18, "vocab", "a multiple of 256 up to 2^18"), (F.Z.used ≤ F.vocab, "used_tokens", "at most vocab"), (0 < Z.layers, "layers", "one or more"),
   (0 < Z.width ∧ Z.width < 2 ^ 14, "d_model", "under 2^14"), (0 < Z.heads ∧ Z.heads < 256 ∧ 0 < Z.sources ∧ Z.sources < 256, "Attention", "named, with heads and kv_heads under 256"),
   (0 < Z.neurons ∧ Z.neurons < 2 ^ 14 ∧ Z.alone.all (· ≤ 2 ^ 15), "MLP.hidden", "an expert's under 2^14, else up to 2^15"), (0 < Z.experts ∧ Z.experts ≤ 256, "MoE.experts", "at most 256 with top_k = 1"),
   (F.Z.epsilon ≤ 2 ^ 64 * (Z.width - 1) + 1 ∧ (fun n => n % 2 ^ (n.size - 8))^[4] F.Z.epsilon = 0, "RMSNorm.eps", "a sum of four bf16 numbers, from 1 to 2^64 (d_model - 1) + 1"), (0 < Z.turns ∧ Z.turns ≤ 8192, "context", "at most 8192 with exact_scores, and so is a chunk"),
   (F.long → Z.bound, "softmax", "rounded_scores wants chunked masks"), (Z.bound → F.mix.isNone, "mask", "no chunks beside Mamba2 or latent experts"),
   (Z.rows.all worded, "pos", "none, or RoPE on whole heads"),
   (Z.rows.all (·.factor.all fun q => q.step < Z.turns + q.offset), "log_position", "it begins past the context; write none"),
   (Bf16.heated (Z.late 1), "log_position", "a factor lies at a tie or reaches 2"),
   (Z.bound → Z.lone, "pos", "chunked layers have one RoPE"), (Z.pins = Z.pinned, "public values", "none beside private dim, private kv_map and normalize = chosen together"),
   ((Z.far ≠ [] → Z.bound) ∧ Z.least ≤ Z.width ∧ (F.mix.isSome → Z.alone = []), "layers", "no such frame"),
   (F.keys ≠ [] ∧ F.keys.all fun k => 0 < k ∧ k ≤ Z.sources, "kv_heads", "a number that divides the greatest heads that it allows"),
   (mix fun _ => Z.strict = (true, true, true) ∧ Z.fixes ≠ [], "Mamba2 or latent", "no private dim, kv_map or tables, and no normalize = chosen at top_k = 1"),
   (mix (·.scan.ok), "Mamba2", "heads under 256, a multiple of groups"),
   (mix fun S => S.experts.ok, "MoE with latent", "top_k to 32, experts to 1024, latent to 2048, hidden to 8192, shared's a multiple of 32"),
   (Z.bound → Z.groups, "kv_map", "grouped beside chunked masks")]
/-- What planner and cards take. -/
def cards : List (Bool × String × String) := let Z := F.Z; let mix (f : Bf16.Mix.Sizes → Bool) := F.mix.all f
  [(F.vocab ∈ [2 ^ 15, 2 ^ 16, 2 ^ 17, 2 ^ 18], "vocab", "a power of two from 2^15 to 2^18"), (Z.layers ≤ if F.long then 51 else 96, "layers", "at most 96, and 51 with rounded_scores"), (256 ∣ Z.width, "d_model", "a multiple of 256"),
   (4 ∣ Z.heads ∧ 8 ∣ Z.heads * Z.sources ∧ Z.heads + 2 * Z.sources ≤ 384, "heads", "a multiple of 4, times kv_heads one of 8, and with twice kv_heads at most 384"),
   (128 ∣ Z.neurons ∧ Z.alone.all fun n => 128 ∣ n ∧ n ≤ 24576, "hidden", "a multiple of 128, of an MLP alone up to 24576"),
   (8 ∣ Z.experts ∧ 8 ≤ Z.experts ∧ Z.experts / 8 * max Z.neurons Z.width ≤ 2 ^ 18, "experts", "a multiple of 8, with an eighth times hidden or d_model at most 2^18"),
   (Z.width * (3 * Z.neurons * (Z.experts + 2) + 256 * (Z.heads + Z.sources)) ≤ 27000000000, "layers", "at most 27,000,000,000 weights a layer"),
   ((Z.rows.filter (·.position ≠ .none)).length ≤ 2 ∧ (Z.rows.filter (·.factor.isSome)).length ≤ 1, "pos", "two values of RoPE and one of log_position at most"),
   (1024 ∣ Z.turns ∧ (Z.bound → Z.turns = 8192), "context", "a multiple of 1024, and chunks of 8192"),
   (Z.bound → (F.long → 8 ∣ Z.heads ∧ Z.heads ≤ 48) ∧ 2 ≤ Z.sources ∧ Z.rows.all (·.position matches .rotary _ _ _ _ _ .none), "chunked", "with rounded_scores heads are a multiple of 8 up to 48; kv_heads two or more, and RoPE has no scaling"),
   (mix fun S => 8 ∣ S.heads ∧ 2 * S.groups ∣ S.heads ∧ S.heads ≤ 16 * S.groups ∧ S.groups ≤ 32, "Mamba2", "heads are a multiple of 8 and of twice groups, at most 16 a group, in up to 32 groups"),
   (mix fun S => 32 ∣ S.pool ∧ [S.latent, S.picked, S.shared].all (128 ∣ ·) ∧ S.pool / 8 * S.picked ≤ 2 ^ 18, "MoE with latent", "experts are a multiple of 32, sizes of 128, and an eighth of experts times hidden is at most 2^18")]
end Floats

/-- Layer i of a stack. -/
def Value.place (i : ℕ) : Value → Value | .times _ _ _ _ x => x.inLayer i | x => (x.entry [i]).inLayer i
/-- The stack may have so many layers. -/
def Value.deep (n : ℕ) : Value → Bool | .times _ low high step _ => low ≤ n ∧ n ≤ high ∧ step ∣ n | .list l => l.length = n | _ => false
namespace Model
variable (model : Model)
def longest : Value := (model.layers.alternatives.find? (·.deep model.depth)).getD default
def named (name : String) : List Value := (model.layers.parts.filter (·.isNode name)).eraseDups
/-- Untrusted: the frame by bounds and words. -/
def gathered : Floats := let all := model.named; let heads := all "Attention"; let latent (x : Value) := !(x.field "latent").isWord "none"; let (several, singles) := (all "MoE").partition latent
  let most (l : List Value) (path : List String) := (l.map (path.foldl Value.field · |>.most)).foldl max 0; let chunk := most (all "chunked") ["length"]; let bound : Bool := chunk ≠ 0
  let mixed : Bool := all "Mamba2" ≠ [] ∨ several ≠ []; let layers := (List.range model.depth).map fun i => (model.longest.place i).ways.map items
  let far (l : List (List Value)) : Bool := bound ∧ l.any fun x => (x.headD default |>.field "mask").isWord "causal"
  let words (l : List (List Value)) := ((l.filterMap (·.head?)).filter (·.isNode "Attention")).map fun x => (x.field "pos", x.field "temperature")
  let seen := ((layers.filter (!far ·)).flatMap words).eraseDups; let (turning, still) := seen.partition (·.1.isNode "RoPE"); let (plain, late) := still.partition (·.2.isWord "none")
  let rows := turning.take 1 ++ plain ++ late ++ turning.drop 1
  let digits : Value → List ℕ := fun | .atom (.real d) => [d.mantissa * 10 ^ d.exponent.toNat, (-d.exponent).toNat] | _ => [0, 0]
  let numbers (r : Value × Value) := let s := r.1.field "scaling"; let x := r.2
    if r.1.isNode "RoPE" then [if s.isNode "llama3" then 3 else 1] ++ digits (r.1.field "theta") ++ [128, 128] ++ ["factor", "low_freq_factor", "high_freq_factor", ""].flatMap (digits <| s.field ·) ++ [(s.field "original_context").number, 0, 128, 1, 0, 0, 0, 0, 0, 0]
    else .replicate 15 0 ++ [128, 1, 0, (x.isNode "log_position").toNat] ++ digits (x.field "scale") ++ [(x.field "floor").number, (x.field "offset").number]
  let chosen (x : Value) : Bool := x.isNode "MoE" ∧ ¬latent x ∧ .word "unit" ∈ (x.field "normalize").alternatives; let norm := model.field "norm"; let narrow := (norm.field "dim").isWord "width"
  let dense := (all "MLP").filter (·.field "gated" = flag true); let lone (l : List (List Value)) : Bool := ¬mixed ∧ l.all fun x => (x.getD 1 default).isNode "MLP"
  let Z : Bf16.Frame := { layers := model.depth, width := model.width.most, heads := most heads ["heads"], sources := most heads ["kv_heads"], turns := if bound then chunk else model.context, bound
                          neurons := if singles ≠ [] then most singles ["expert", "hidden"] else if mixed ∧ dense ≠ [] then most dense ["hidden"] / 2 else 128
                          experts := if singles = [] then 16 else most singles ["experts"], fixes := if seen.any (·.1 = .secret) then [] else rows.flatMap numbers
                          strict := (heads.all (·.field "kv_map" |>.isWord "grouped"), !singles.any chosen, narrow) }
  let top := most several ["top_k"]; let pick (one zero : Bool) := if one = zero then 2 else one.toNat
  let seat (l : List (List Value)) : List ℕ := let own := words l; let (squared, gated) := (l.filterMap (·[1]?)).partition latent; let dense (x : Value) : Bool := x.isNode "MLP" ∨ chosen x
    let span := (squared.head?.bind (·.field "top_k" |>.span)).getD (0, top, 1)
    [if lone l then 2 else pick (gated.any dense) (gated.any (!dense ·)), if far l ∨ Z.fixes = [] ∨ rows.all (· ∈ own) then 0 else ((rows.zipIdx.filter (·.1 ∈ own)).map (2 ^ ·.2)).sum,
      if 1 < span.1 then span.1 else 0, if span.2.1 < top then span.2.1 else 0]
  let every := List.range' 1 (min Z.heads Z.sources); let has (x : Value) (n : ℕ) := covers (fun _ => .int n) x (.int n)
  let groups := every.filter fun k => let n := Z.heads / k * k; heads.all fun x => has (x.field "heads") n ∧ has (x.field "kv_heads") k ∧ (x.field "heads" = x.field "kv_heads" → n = k)
  let groups := if ¬Z.groups ∨ groups = every then [] else if groups = [] then [0] else groups; let least := model.width.span.elim 0 (·.1); let scan n key := if all "Mamba2" = [] then n else most (all "Mamba2") [key]
  let whole := [if narrow ∧ 1 < least then least else 0, if narrow then (norm.field "eps").number else 0, if model.usedTokens.isWord "all" then model.vocab else model.usedTokens.number, groups.length]
  let seats := layers.map seat; let late := ((layers.filter far).flatMap words).find? (·.2.isNode "log_position")
  let kinds := layers.map fun l => let (squared, gated) := (l.filterMap (·[1]?)).partition latent
    (l.any (·.headD default |>.isNode "Mamba2")).toNat + 2 * (!(words l).isEmpty).toNat + 4 * (!gated.isEmpty).toNat + 8 * (!squared.isEmpty).toNat
  { Z := { Z with pins := if whole = [0, 0, 0, 0] ∧ seats.all (· = [2, 0, 0, 0]) then [] else whole ++ groups ++ seats.flatten, far := (layers.zipIdx.filter (far ·.1)).map (·.2)
                  alone := if layers.any lone then layers.map fun l => if lone l then most (l.filterMap (·[1]?)) ["hidden"] else 0 else [], warm := late.elim [] (digits <| ·.2.field "scale"), mix := if mixed ∧ kinds.any (· ≠ 15) then kinds else [] }
    mix := if mixed then let own n path := if several = [] then n else most several path; some ⟨own 32 ["experts"], own 1 ["top_k"], own 128 ["latent"], own 128 ["expert", "hidden"], own 128 ["shared", "hidden"], scan 8 "heads", scan 2 "groups"⟩ else none
    long := (model.field "softmax").isWord "rounded_scores", vocab := model.vocab }
variable (F : Floats)
/-- The text's variables in a member that is read from weights with k key heads. -/
def reading (k : ℕ) : List (String × Value) := let name (n : Value) : Value → Option (String × Value) := fun | .size x .. | .once x _ => some (x, n) | _ => none; let heads := model.named "Attention"
  (name (F.width false) model.width).toList ++ (name F.epsilon ((model.field "norm").field "eps")).toList ++ heads.filterMap (name (.int k) <| ·.field "kv_heads") ++ heads.filterMap (name (.int (F.heads k)) <| ·.field "heads") ++
    (model.value.parts.filterMap fun x => name (.int x.most) x).eraseDups
/-- The frame's variables in a member of the text. -/
def laying (x : String) : Value := if x = "W" then model.width else if x = "K" then ((model.named "Attention").headD default).field "kv_heads" else (model.field "norm").field "eps"
def among : List Value → Value | [] => .word "nothing" | [x] => x | x :: l => .choice x (among l)
/-- Pairs of which the first is to cover the second. -/
def pairs (τ : String → Value) (text : Bool) (l : List (String × Value × Value)) : Except String Unit := l.forM fun q => if covers τ q.2.1 q.2.2 then .ok () else
  .error <| if text ∧ items q.2.2 ≠ [] ∧ (List.range 2).all fun j => q.2.1.ways.any fun x => match (items x)[j]?, (items q.2.2)[j]? with | some a, some b => covers τ a b | a, b => a.isNone ∧ b.isNone then
    q.1 ++ ": in bf16 the choice of the first block can't depend on that of the second" else ((misses τ (fun a b => let (a, b) := if text then (a, b) else (b, a); s!"{a.gist} can't be proved; the circuit has {b.gist} there") q.1 q.2.1 q.2.2).headD (0, q.1)).2
/-- **Pairs that test that all instances can be laid in the frame.** -/
def offered : List (String × Value × Value) := (F.fields true).map (fun q => (q.1, q.2, model.field q.1)) ++
  model.layers.alternatives.flatMap fun s => (List.range s.most).flatMap fun i => let all := among (F.forms true F.Z.sources i); (s.place i).ways.map (s!"layer {i}", all, ·)
/-- A member's key heads are allowed, or it has as many heads, and a larger number serves. -/
def grouped : Bool := let all := (model.layers.alternatives.flatMap fun s => (List.range s.most).flatMap fun i => (s.place i).ways).eraseDups
  F.Z.groups → ∀ k ≤ F.Z.sources, k = 0 ∨ k ∈ F.keys ∨ all.all fun
    | .list (.node name l :: _) => name = "Attention" → let x := (Value.node name l).field "heads"; let y := (Value.node name l).field "kv_heads"
      x.span.any fun h => y.span.any fun q => (k < q.1 ∨ q.2.1 < k ∨ h.2.1 / k * k < h.1) ∨ (x = y ∧ ¬x.anew) ∧ F.Z.heads ∈ F.keys ∧ k ≤ F.Z.heads
    | _ => false
/-- **Pairs that test that what the frame holds is an instance.** -/
def served (k : ℕ) : List (String × Value × Value) := (F.fields false).map (fun q => (q.1, model.field q.1, q.2)) ++
  (List.range F.Z.layers).flatMap fun i => let own := model.longest.place i; (F.forms false k i).map (s!"layer {i}", own, ·)
abbrev Sized : Prop := (model.vocab = F.vocab ∧ model.context = F.context) ∧ model.depth = F.Z.layers ∧ model.width.most = F.Z.width ∧
  (model.most "MoE" fun x => if (x.field "latent").isWord "none" then .int 0 else x.field "experts") = F.latent
def fitting : Except String Unit := do
  need (model.scheme = .bf16 ∧ model.requires = [] ∧ model.variants = []) "model" "bf16 has no require lines, and one variant is proved"
  need (model.fields.all fun q => q.1 = "layers" ∨ q.1 ∈ (F.fields false).map (·.1) ∧ ∀ i ≤ F.Z.layers, q.2.inLayer i = q.2) "model" "bf16 has no such field, and none by layer"
  need (model.longest ∈ model.layers.alternatives ∧ model.longest.deep F.Z.layers ∧ model.layers.alternatives.all (·.most ≤ F.Z.layers)) "layers" "a list, a count times a layer, or a choice of these"
  need (model.value.parts.all (·.span.all (·.2.2 = 1))) "step" "sizes in bf16 have none"
  F.limits.forM fun q => need q.1 q.2.1 q.2.2
  need F.tidy "layers" "each begins with Attention or Mamba2"
  pairs model.laying false (model.offered F)
  need (model.Sized F) "model" "no such frame"
  need (model.grouped F) "kv_heads" "some of its values don't divide the heads of all blocks"
  F.keys.forM fun k => let τ := model.reading F k; pairs (fun x => (τ.lookup x).getD .secret) true (model.served F k)
/-- **The frame of a model block in bf16**, or the first thing that can't be proved. -/
def framed : Except String Floats := do model.fitting model.gathered; pure model.gathered
def floats : Except String Lineup := (·.lineup) <$> model.framed
/-- Variants are the short and the long function of one frame. -/
def paired : Except String Unit := if model.variants = [] then .ok () else do
  let a ← (model.variant 0).floats; let b ← (model.variant 1).floats
  need (model.variants.length = 2 ∧ ¬a.afar ∧ b.afar ∧ a.framed.bytes = b.framed.bytes) "variant" "just two, in bf16 with chunked masks: exact_scores, then rounded_scores"
end Model
end KL.Dsl
