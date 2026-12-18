-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkTen.lean: from a text with range_check = keygen to the settings of KL/Ten (statement/fitted.py, settings). Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.TransformerGlue
import KL.EvalTransformer
import KL.TenBare
import KL.SaysCurveTurn
namespace KL.Eval.Int
open Dsl (Value Decimal)

/-! ## From numbers to settings, without the widths of tables -/
def Format.bits : Format → ℕ | int b => b | _ => 0
/-- The planes for what a clamp takes off numbers up to the bound, less one. -/
def Clamped.excess (x : Clamped) (bound : ℕ) : ℕ := (max (bound / 2 ^ (x.bits - x.saturatingBits) + 1 - 2 ^ (x.saturatingBits - 1)) 1).size - if x.flag = .symmetric then 1 else 0
def RMSNorm.ten (x : RMSNorm) : Ten.Norm :=
  { eps := x.eps, target := x.targetNorm * 2 ^ x.shift, gain := x.residualGain.getD 0, shift := x.shift, top := x.out.saturatingBits, excess := x.out.excess (x.targetNorm + 4), root := 0, m := 0, spill := 0, unsigned := x.out.flag = .symmetric }
def SpectralBound.list : SpectralBound → List ℤ | given l => l | _ => []
def Activation.pieces : Activation → List PiecewiseCurve | piecewise _ l => l | _ => []
def PiecewiseCurve.ten (gate : ℤ) (x : PiecewiseCurve) : Ten.Group := ⟨gate.toNat, x.cut, x.line.getD 0 0, x.line.getD 1 0, x.lag, x.slope, x.lift, x.line.drop 2, []⟩
def MLP.weight (x : MLP) : ℤ := x.downScale.headD 0
def MLP.loud (x : MLP) : ℤ := x.downScale.getLastD 0 / x.weight
def MLP.ten (x : MLP) : Ten.Half := { left := 0, stages := x.act.steps, shift := x.shift, groups := (x.gateScale.zipWith PiecewiseCurve.ten x.act.pieces).toArray, weight := x.weight, loud := x.loud, bits := x.down.bits, own := 0 }
def Experts.ten (x : Experts) : Ten.Router := { sigmoid := x.gate.curve.1, share := x.gate.curve.2, bits := x.gate.outBits, weightBits := x.router.bits, half := x.expert.ten, far := 0, under := 0, gap := 0 }
def block (a : Attention) (n : FeedForward) : Ten.Block :=
  { rotary := a.pos.isSome, q := ⟨a.qScale.flatten.toArray, a.qShift, a.qSpectralBound.list.toArray⟩, k := ⟨a.kScale.flatten.toArray, a.kShift, a.kSpectralBound.list.toArray⟩, boost := a.scoreScale
    v := ⟨a.vShift, a.v.bits, a.v.saturatingBits, a.v.excess (max a.qkv.maxSum (2 ^ 22) / 2 ^ a.vShift + 1), 0⟩, soft := a.softmax.curve.soft a.pvShift, scale := a.pvScale.toArray, weight := a.outScale
    keep := n.residual.scale, bits := a.out.bits, inner := a.norm.ten, outer := n.residual.norm.ten, code := a.norm.code.coding, plain := n.mlp.ten, router := n.routed.map (·.ten) }
/-- Untrusted: the test rotaryOk shows that these are the nearest integers. -/
def column (A : ℤ) (z : Says.Turn) : ℕ → Says.Turn → Array (ℤ × ℤ) → Array (ℤ × ℤ)
  | 0, _, a => a | n + 1, w, a => let near x := (2 * A * x + Says.one) / (2 * Says.one); column A z n (w.mul z) (a.push (near w.re, near w.im))
def angles (base amplitude rows : ℕ) : Array (ℤ × ℤ) :=
  let all := (Array.range 64).map fun p => column amplitude (.of (Nat.sqrt^[6] ((2 ^ 80) ^ 64 / base ^ p))) rows ⟨Says.one, 0, 0⟩ #[]
  (Array.range (64 * rows)).map fun k => (all.getD (k % 64) #[]).getD (k / 64) 0
def warmth (n : ℕ) : Array ℤ := (Array.range n).map (LogPosition.at ⟨1, 0⟩)
def RoPE.base (x : RoPE) : ℕ := x.theta.elim 0 fun d => d.mantissa * 10 ^ d.exponent.toNat
def RoPE.size (x : RoPE) : ℕ := x.amplitude.elim id fun _ => 0
namespace Numbers
variable (x : Numbers)
def first {α} (f : Attention × FeedForward → Option α) : Option α := x.layers.findSome? f
def heads : ℕ × ℕ := (x.first fun l => (l.1.heads, l.1.kvHeads)).getD 0
def sum : ℕ := (x.first (·.1.qkv.maxSum)).getD 0
def logit : ℕ := x.ends.head.proj.elim (·.maxSum) fun _ => 0
def rope : Option RoPE := x.first (·.1.pos)
def routed : Option Experts := x.first (·.2.routed)
/-- Chunk and block. -/
def chunked : Option (ℕ × ℕ) := x.first (·.1.softmax.blockwise.map fun b => (b.chunk, b.block))
def rows : ℕ := x.chunked.elim ((x.ends.context + 31) / 32 * 32) (·.1)
/-- If no layer turns, the table isn't read. -/
def base : ℕ := x.rope.elim 10000 (·.base)
def amplitude : ℕ := x.rope.elim 512 (·.size)
def turns : Array (ℤ × ℤ) := angles x.base x.amplitude x.rows
def longer : Option Ten.Longer := x.chunked.map fun c => ⟨c.1, c.2, 11, 1, warmth (max ((x.ends.context + c.1 - 1) / c.1 + 1) (if c.1 = 8192 then 33 else 0)), (x.layers.map (·.1.softmax.blockwise.elim default fun b => ⟨b.rescaleBits, b.guardBits, b.rescaleFactors⟩)).toArray⟩
/-- Rows of embedding and head: a multiple of 512 whose runs of 256 fall into groups of 8 to 20. -/
def lines (vocab : ℕ) : ℕ := 512 * ((List.range' ((vocab + 511) / 512) 4).find? fun k => ∃ d ∈ List.range' 8 13, d ∣ 2 * k).getD 0
/-- Without experts the programs have room for eight. -/
def dims : Except String Ten.Dims := let E := x.ends
  Ten.Dims.make E.dModel (x.heads.1 / x.heads.2) x.heads.2 (x.routed.elim 8 (·.experts)) E.vocab (lines E.vocab) (match E.usedTokens with | .first n => n | _ => E.vocab)
def settings (dims : Ten.Dims) : Ten.Settings := let turns := x.turns
  { code := x.ends.embedding.norm.code.coding, sum := x.sum, logit := x.logit, unit := x.ends.head.shift + 10, embedding := x.ends.embedding.weights.bits, start := x.ends.embedding.norm.ten
    cos := turns.map (·.1), sin := turns.map (·.2), layers := (x.layers.map fun l => block l.1 l.2).toArray, dims, longer := x.longer }
end Numbers

/-! ## What is offered, each rule with its message -/
abbrev Rules := List (Bool × String)
def Format.within (x : Format) (low high : ℕ) : Bool := x = .int x.bits ∧ low ≤ x.bits ∧ x.bits ≤ high
def RMSNorm.rules (x : RMSNorm) (code : Option ByteCode) : Rules :=
  [(x.out.bits = x.code.bits + 3, "RMSNorm.out has three bits more than the code"), (x.out.flag ≠ .none, "clamped.flag = none isn't offered beside range_check = keygen"),
   (x.residualGain.isSome = code.isSome, "RMSNorm.residual_gain is none just behind Attention"), (∀ c ∈ code, x.code = c, "RMSNorm.code is one for all norms with residual_gain")]
def CodedLinear.rules (x : CodedLinear) (sum : ℕ) : Rules :=
  [(x.weights = .int 8, "CodedLinear.weights is int(8)"), (x.maxSum = sum, "CodedLinear.max_sum is one for all but the head"), (x.nonlinearityBound, "CodedLinear.nonlinearity_bound = none isn't offered beside range_check = keygen")]
def MLP.rules (x : MLP) (sum : ℕ) : Rules := let n := x.hidden / 128; x.gateUp.rules sum ++ show Rules from
  [(x.hidden = 128 * n ∧ 0 < n ∧ n ≤ 256, "MLP.hidden is a multiple of 128, up to 32768"), (x.gateScale.length = n ∧ ∀ g ∈ x.gateScale, 0 < g ∧ g ∣ 96, "MLP.gate_scale has a divisor of 96 for each group"),
   (x.act = .piecewise x.act.steps x.act.pieces, "piecewise_bits isn't offered beside range_check = keygen"), (x.act.pieces.length = n ∧ ∀ p ∈ x.act.pieces, 2 ≤ p.line.length, "piecewise.curves has a row for each group"),
   (x.down.within 8 10, "MLP.down has int(8) to int(10)"), (x.downScale = .replicate (n - 1) x.weight ++ [x.weight * x.loud] ∧ 0 < x.weight ∧ 0 < x.loud, "MLP.down_scale is w, .., w, and a multiple of w")]
def RoPE.rules (x : RoPE) (chunk : Option ℕ) : Rules :=
  [(x.theta.any fun d => ¬d.negative ∧ 0 ≤ d.exponent ∧ d.exponent ≤ 14, "RoPE.theta is a whole number"), (x.nearest, "RoPE has table = nearest, without turn and scaling"),
   (x.amplitude = .inl x.size ∧ 512 ≤ x.size ∧ x.size ≤ 8192, "RoPE.amplitude is from 512 to 8192"), (x.period = chunk, "RoPE.period is the chunk just beside blockwise")]
def Blockwise.rules (b : Blockwise) (a : Attention) : Rules :=
  [(if a.pos.isSome ∧ b.block = b.chunk then (b.rescaleFactors, b.rescaleBits, b.guardBits) = ([], 0, 0) else b.rescaleFactors.head? = some (2 ^ b.rescaleBits) ∧ b.block ≤ 2048, "blockwise.rescale_factors begin with 2^rescale_bits in blocks up to 2048; a chunk of one block has none"),
   (a.softmax.curve.cells.isSome, "blockwise wants a curve in cells"), (∀ x ∈ b.rescaleFactors, 0 < x, "blockwise.rescale_factors are positive")]
def Attention.rules (a : Attention) (x : Numbers) : Rules := let chunk := x.chunked.map (·.1); let bound (b : SpectralBound) n : Bool := b = .none ∨ b = .given b.list ∧ b.list.length = n
  let scales (l : List (List ℤ)) n : Bool := l.length = n ∧ ∀ r ∈ l, r.length = 64
  a.qkv.rules x.sum ++ a.norm.rules none ++ a.softmax.blockwise.elim [] (·.rules a) ++ show Rules from
  [((a.heads, a.kvHeads) = x.heads, "Attention.heads and kv_heads are one value a model"), (a.firstKv = .int 23, "Attention.first_kv is int(23)"),
   (a.pos = none ∨ a.pos = x.rope, "RoPE is one value a model"), (a.softmax.blockwise.map (fun b => (b.chunk, b.block)) = x.chunked, "blockwise is in all Attention, with one chunk and block, or in none"),
   (a.mask = if a.pos.isSome then chunk else none, "Attention.mask is chunked just beside RoPE and blockwise"),
   (a.temperature = if a.pos.isSome then none else chunk.map (⟨·, 1⟩), "Attention.temperature is log_position(scale = 0.1, floor = chunk) just beside blockwise and pos = none"),
   (scales a.qScale a.heads ∧ scales a.kScale a.kvHeads ∧ a.pvScale.length = a.heads, "q_scale, k_scale and pv_scale have an entry for each head"),
   (bound a.qSpectralBound a.heads ∧ bound a.kSpectralBound a.kvHeads, "q_spectral_bound and k_spectral_bound are none, or have an entry for each head"), (a.scoreScale = 1, "Attention.score_scale is 1 beside range_check = keygen"),
   (a.v.flag = .signed, "Attention.v has flag = signed beside range_check = keygen"), (a.softmax.curve.formed, "Attention.softmax: the curve has terms that aren't read, or too small a shift"),
   (a.minReciprocal = 0, "Attention.min_reciprocal isn't offered beside range_check = keygen"), (a.out.within 8 10, "Attention.out has int(8) to int(10)"),
   (∀ r ∈ a.qSpectralBound.list ++ a.kSpectralBound.list, |r| ≤ 2 ^ 41, "q_spectral_bound and k_spectral_bound are at most 2^41"), (a.qSpectralBound = .none ↔ a.kSpectralBound = .none, "q_spectral_bound and k_spectral_bound are both none, or neither")]
def FeedForward.rules (n : FeedForward) (x : Numbers) : Rules := n.mlp.rules x.sum ++ n.residual.norm.rules x.ends.embedding.norm.code ++ n.routed.elim [] fun r => r.expert.rules x.sum ++ show Rules from
  [(x.routed.any fun y => r.experts = y.experts ∧ r.router = y.router, "MoE.experts and router are one value a model"), (r.router.within 9 16, "MoE.router has int(9) to int(16)"),
   (r.gate.formed, "MoE.gate: the curve has terms that aren't read, or too small a shift"), (r.expert.down = n.mlp.down, "expert and shared have one format of down")]
def Numbers.rules (x : Numbers) : Rules := let E := x.ends; let H := E.head
  [(E.keygen, "range_check is keygen"), (x.layers ≠ [] ∧ x.layers.length ≤ 256, "1 to 256 layers"), (E.usedTokens ≠ .marked, "used_tokens = private isn't offered beside range_check = keygen"), (x.heads.2 ∣ x.heads.1, "heads is a multiple of kv_heads"),
   (1024 ≤ x.rows ∧ x.rows ≤ 8192 ∧ ∀ c ∈ x.chunked, 1024 < c.1 ∧ c.2 ∣ c.1 ∧ E.context ≤ 32 * c.1, "context is from 1024 to 8192, or up to 32 chunks of whole blocks, of over 1024 and up to 8192"),
   (E.embedding.weights.within 15 23, "Embedding.weights has int(15) to int(23)"), (H.proj = .inl ⟨.int 8, x.logit, true⟩ ∧ H.maxLogit = none, "Head.proj is a CodedLinear of int(8) with nonlinearity_bound = standard beside range_check = keygen"),
   (H.scale = 1, "Head.scale is 1 beside range_check = keygen"), (H.maskBits + 1 = (2 * x.logit + 32 * 2 ^ (H.shift + 10)).size, "Head.mask_bits is one less than the bits of 2 max_sum + 2^(shift + 15)")] ++
  E.embedding.norm.rules E.embedding.norm.code ++ x.rope.elim [] (·.rules (x.chunked.map (·.1))) ++
  x.layers.zipIdx.flatMap fun l => (l.1.1.rules x ++ l.1.2.rules x).map fun r => (r.1, s!"layer {l.2}, {r.2}")
def Numbers.offered (x : Numbers) : Bool := x.rules.all (·.1)
/-- The angles are the nearest integers. -/
def Numbers.rounded (x : Numbers) (S : Ten.Settings) : Bool := Says.rotaryOk x.base S.cos S.sin ∧ S.cos.getD 0 0 = x.amplitude ∧ S.cos.size = 64 * x.rows
theorem Numbers.nearest {x : Numbers} {S} (h : x.rounded S) {t p : ℕ} (ht : t < x.rows) (hp : p < 64) : let ω : ℝ := t * x.base ^ (-(p : ℝ) / 64)
    (S.cos.getD (64 * t + p) 0, S.sin.getD (64 * t + p) 0) = (⌊x.amplitude * Real.cos ω + 1 / 2⌋, ⌊x.amplitude * Real.sin ω + 1 / 2⌋) := by
  obtain ⟨a, b, c⟩ := of_decide_eq_true h; obtain ⟨A, -, k⟩ := Says.rotary_of a
  have e := (k 0 (by omega) 0 (by omega)).1; simp only [mul_zero, add_zero, b, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, round_intCast] at e
  subst e; simpa only [round_eq, Prod.mk.injEq, Int.cast_natCast, Nat.cast_ofNat] using k t (by omega) p hp
theorem warmth_at {n c o t} (h : (t + o) / c < n) : (warmth n).getD ((t + o) / c) 0 = LogPosition.at ⟨c, o⟩ t := by simp [warmth, h, LogPosition.at]

/-! ## Untrusted: numbers from a text -/
namespace Read
variable (v : Value)
def some? {α} (f : Value → α) : Option α := if v.isWord "none" then none else f v
/-- Exponents and sizes are cut, so that a text can't ask for huge numbers. -/
def n (key : String) : ℕ := min (v.field key).number (if key.endsWith "shift" ∨ key.endsWith "bits" ∨ key ∈ ["saturating_bits", "pins"] then 64 else if key ∈ ["hidden", "chunk"] then 32768 else 2 ^ 60)
def z (key : String) : ℤ := (v.field key).integer
def list (key : String) (size : ℕ) : List ℤ := ((v.field key).spread [size]).integers
def grid : List (List ℤ) := v.items.map (·.integers)
def real : Decimal := match v with | .atom (.real d) => d | _ => { mantissa := 0 }
def format : Format := if v.isNode "uint" then .uint v.width else if v.isNode "bytes" then .bytes v.width else if v.isNode "range" then .range (z v "low") (z v "high") else .int v.width
def clamped : Clamped := ⟨n v "bits", n v "saturating_bits", ([Flag.signed, .symmetric].find? ((v.field "flag").isWord ·.word)).getD .none⟩
def norm : RMSNorm := ⟨z v "eps", n v "target_norm", n v "shift", clamped (v.field "out"), ([ByteCode.code9x3, .code11x2, .code11x3].find? ((v.field "code").isWord ·.word)).getD .code10x2, some? (v.field "residual_gain") (·.integer)⟩
def coded : CodedLinear := ⟨format (v.field "weights"), n v "max_sum", (v.field "nonlinearity_bound").isWord "standard"⟩
def curve : BitCurve := ⟨n v "shift", z v "offset", some? (v.field "cells") (⟨grid ·, n v "pins", (v.field "lengths").integers, grid (v.field "rule")⟩),
  (v.field "gates").items.map grid, (v.field "forms").items.map grid⟩
def power : ExpTable := if v.isNode "exp16" then .exp16 (n v "shift") else if v.isNode "bit_curve" then .bitCurve (curve v) else .exp18 (n v "shift")
def share : SigmoidTable := if v.isNode "sigmoid11" then .sigmoid11 (n v "shift") else if v.isNode "bit_curve" then .bitCurve (curve v) (n v "out_bits") else .sigmoid10 (n v "shift")
def rope : RoPE := ⟨if (v.field "table").isWord "nearest" then .nearest (real (v.field "theta")) (n v "amplitude") else
  .recurrence ((grid ((v.field "rotation").spread [64, 2])).map fun r => (r.getD 0 0, r.getD 1 0)) (.inl (n v "amplitude")), some? (v.field "period") (·.number)⟩
def act : Activation := let steps := (v.field "steps").items.map fun s => ((s.entry [0]).number, (s.entry [1]).number)
  if v.isNode "piecewise_bits" then .piecewiseBits steps ((v.field "coefs").items.map grid) else .piecewise steps ((v.field "curves").items.map fun r => let l i := (r.entry [i]).integers; ⟨(r.entry [0]).number, l 1, l 2, l 3, l 4⟩)
def linear (key : String) : Format := format ((v.field key).field "weights")
def softmax : Softmax := if v.isNode "blockwise" then ⟨power (v.field "curve"), some ⟨n v "chunk", n v "block", (v.field "rescale_factors").integers, n v "rescale_bits", n v "guard_bits"⟩⟩ else ⟨power v, none⟩
def attention : Attention := let H := min (n v "heads") 512; let K := min (n v "kv_heads") 512; let f := v.field
  let bound key size : SpectralBound := if (f key).isWord "none" then .none else if (f key).isWord "implied" then .implied else .given (list v key size)
  ⟨H, K, coded (f "qkv"), format (f "first_kv"), some? (f "pos") rope, some? (f "temperature") fun t => ⟨n t "floor", n t "offset"⟩,
    if (f "mask").isNode "chunked" then n (f "mask") "length" else none, grid ((f "q_scale").spread [H, 64]), grid ((f "k_scale").spread [K, 64]), n v "q_shift", n v "k_shift", n v "v_shift",
    bound "q_spectral_bound" H, bound "k_spectral_bound" K, z v "score_scale", clamped (f "v"), softmax (f "softmax"), list v "pv_scale" H, n v "pv_shift", n v "min_reciprocal", linear v "out", z v "out_scale", norm (f "norm")⟩
def mlp : MLP := let G := min (n v "hidden" / 128) 256; ⟨n v "hidden", coded (v.field "gate_up"), list v "gate_scale" G, act (v.field "act"), n v "shift", linear v "down", list v "down_scale" G⟩
def neurons : FeedForward := let close : Residual := ⟨z v "residual_scale", norm (v.field "norm")⟩
  if v.isNode "MoE" then ⟨mlp (v.field "shared"), some ⟨n v "experts", linear v "router", share (v.field "gate"), mlp (v.field "expert")⟩, close⟩ else ⟨mlp v, none, close⟩
def head : Head := let p := v.field "proj"; ⟨if p.isNode "Linear" then .inr (linear v "proj") else .inl (coded p), some? (v.field "max_logit") (·.number), z v "scale", n v "shift", n v "mask_bits"⟩
def ends (f : String → Value) : Ends := ⟨(f "range_check").isWord "keygen", (f "vocab").number, match f "used_tokens" with | .int k => .first k.toNat | _ => .all, (f "d_model").number, (f "context").number,
  ⟨format ((f "embedding").field "weights"), norm ((f "embedding").field "norm")⟩, head (f "head")⟩
end Read
end KL.Eval.Int

namespace KL.Dsl
open Eval Eval.Int Walk
instance (n v) : Decidable (IsConstant n v) := by unfold IsConstant; infer_instance
/-- The fields where one integer may stand for all entries. -/
def Walk.spreads (key : String) : Bool := key ∈ ["q_scale", "k_scale", "q_spectral_bound", "k_spectral_bound", "pv_scale", "gate_scale", "down_scale"]
mutual
/-- A public text admits the value, or the place where it doesn't. -/
def Walk.admit (all : Bool) (path : String) : (text due : Value) → Except String Unit
  | .int n, v => need (IsConstant n v ∧ (all ∨ v = .int n)) path s!"{n} can't be proved; the circuit has {v.gist} there"
  | .node a x, .node b y => if a = b then admitFields s!"{path}, {a}" x y else refuse path s!"{a} can't be proved; the circuit has {b} there"
  | .list x, .list y => admitItems all path x y
  | .atom a, v => equal path (.atom a) v
  | a, _ => refuse path s!"{a.gist} isn't offered beside range_check = keygen"
termination_by structural a => a
def Walk.admitItems (all : Bool) (path : String) : List Value → List Value → Except String Unit
  | [], [] => .ok () | a :: x, b :: y => admit all path a b >>= fun _ => admitItems all path x y | _, _ => refuse path "a list of another length is due"
termination_by structural a => a
def Walk.admitFields (path : String) : List (String × Value) → List (String × Value) → Except String Unit
  | [], [] => .ok () | (k, a) :: x, (l, b) :: y => need (k = l) path s!"the field {l} is due" >>= fun _ => admit (spreads k) (path ++ "." ++ k) a b >>= fun _ => admitFields path x y | _, _ => refuse path "other fields are due"
termination_by structural a => a
end
mutual
theorem Walk.admit_ok {σ all} : ∀ (a : Value) {p b u}, admit all p a b = .ok u → Admits σ a b
  | .atom a, _, b, _, h => by
    cases a
    case int => rw [admit] at h; rw [Admits]; exact (of_decide_eq_true (need_ok h)).1
    all_goals (rw [admit] at h; simp only [Admits]; exact (equal_ok h).symm; nofun)
  | .node a x, _, b, _, h => by
    cases b <;> simp only [admit] at h <;> try cases h
    split at h; swap; · cases h
    subst_vars; exact ⟨_, rfl, fields_ok x h⟩
  | .list x, _, b, _, h => by
    cases b <;> simp only [admit] at h <;> try cases h
    exact ⟨_, rfl, items_ok x h⟩
  | .byLayer .., _, _, _, h | .size .., _, _, _, h | .upTo .., _, _, _, h | .secret, _, _, _, h | .once .., _, _, _, h | .automaton .., _, _, _, h | .choice .., _, _, _, h | .times .., _, _, _, h => by simp only [admit] at h; cases h
theorem Walk.items_ok {σ all} : ∀ (x : List Value) {p y u}, admitItems all p x y = .ok u → ItemsAdmit σ x y
  | [], _, [], _, _ => rfl | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by cases h
  | a :: x, _, _ :: _, _, h => let ⟨_, s, t⟩ := bind_ok h; ⟨_, _, rfl, admit_ok a s, items_ok x t⟩
theorem Walk.fields_ok {σ} : ∀ (x : List (String × Value)) {p y u}, admitFields p x y = .ok u → FieldsAdmit σ x y
  | [], _, [], _, _ => rfl | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by cases h
  | (_, a) :: x, _, (_, _) :: _, _, h => by
    obtain ⟨_, r, h⟩ := bind_ok h; obtain ⟨_, s, t⟩ := bind_ok h; cases of_decide_eq_true (need_ok r); exact ⟨_, _, rfl, admit_ok a s, fields_ok x t⟩
end
namespace Model
variable (m : Model)
/-- **The numbers that the text writes**, if all are public and offered. -/
def numbers : Except String Numbers := let items := m.layers.items; let layers := items.mapIdx Value.inLayer; let last key := (m.field key).inLayer items.length
  let x : Numbers := ⟨Read.ends last, layers.map fun l => (Read.attention (l.entry [0]), Read.neurons (l.entry [1]))⟩; do
  need (m.scheme = .transformer ∧ m.requires = []) "model" "range_check = keygen is of int_transformer, without require lines"
  need (m.layers matches .list _) "layers" "a private depth or order isn't offered beside range_check = keygen"
  x.ends.fields.forM fun f => admit false f.1 (last f.1) f.2
  (layers.zip x.written).zipIdx.forM fun l => admit false s!"layer {l.2}" l.1.1 l.1.2
  x.rules.forM fun r => need r.1 "model" r.2
  pure x
abbrev SizedAs (x : Numbers) : Prop := (x.ends.vocab, x.ends.context, x.ends.dModel, x.layers.length) = (m.vocab, m.context, m.width.most, m.depth)
/-- **The settings.** -/
def ten : Except String Ten.Settings := do
  let x ← m.numbers; let D ← x.dims; let S := x.settings D
  need (x.rounded S) "RoPE" "an entry of the table is too near a tie"
  need (m.SizedAs x) "model" "vocab, context and d_model don't go by layer"
  pure S
/-- The text admits these numbers. -/
def Writes (x : Numbers) : Prop := m.scheme = .transformer ∧ ∀ σ, AdmitsLayers σ m.layers x.written ∧ ∀ f ∈ x.ends.fields, Admits σ ((m.field f.1).inLayer x.layers.length) f.2
variable {m}
theorem items_of {σ} : ∀ {x y : List Value}, x.length = y.length → (∀ q ∈ x.zip y, Admits σ q.1 q.2) → ItemsAdmit σ x y
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, e, h => ⟨_, _, rfl, h _ (.head _), items_of (Nat.succ.inj e) fun q k => h q (.tail _ k)⟩
theorem numbers_ok {x} (h : m.numbers = .ok x) : x.offered ∧ m.requires = [] ∧ m.Writes x := by
  obtain ⟨_, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; obtain ⟨_, d, h⟩ := bind_ok h; obtain ⟨_, e, h⟩ := bind_ok h
  replace a := of_decide_eq_true (need_ok a); replace b := need_ok b; have len : x.layers.length = m.layers.items.length := by cases h; simp
  rw [show _ = x from Except.ok.inj h] at c d e
  refine ⟨List.all_eq_true.2 fun r k => need_ok (forM_ok e r k), a.2, a.1, fun σ => ⟨?_, fun f k => len ▸ admit_ok _ (forM_ok c f k)⟩⟩
  generalize m.layers = L at b d len; cases L <;> try cases b
  refine items_of (by simpa [Numbers.written, Value.items] using len.symm) fun q k => ?_
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem k
  exact admit_ok _ (forM_ok d (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt)))
theorem ten_ok {S} (h : m.ten = .ok S) : ∃ x : Numbers, (x.offered ∧ m.requires = [] ∧ m.Writes x) ∧ (x.dims = .ok S.dims ∧ S = x.settings S.dims) ∧ x.rounded S := by
  obtain ⟨x, a, h⟩ := bind_ok h; obtain ⟨D, d, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; cases h; exact ⟨x, numbers_ok a, ⟨d, rfl⟩, need_ok b⟩
theorem ten_sized {S} (h : m.ten = .ok S) : ∃ x, (m.numbers = .ok x ∧ m.SizedAs x) ∧ (x.dims = .ok S.dims ∧ S = x.settings S.dims) ∧ x.rounded S := by
  obtain ⟨x, a, h⟩ := bind_ok h; obtain ⟨D, d, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; cases h; exact ⟨x, ⟨a, of_decide_eq_true (need_ok c)⟩, ⟨d, rfl⟩, need_ok b⟩
end Model
end KL.Dsl
