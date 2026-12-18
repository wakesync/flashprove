-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatTransformerKit.lean: the blocks of int_transformer against the rules of KL/SaysInts. -/
import KL.EvalTransformer
import KL.TransformerTables
import KL.SeatBits
import KL.SeatKit
import KL.SeatTransformerMix
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Says
open Says.Ints (Scale Input Stream Numbers normed halved columns)
open StatementLanguage hiding Model Attention Experts Block
theorem round_pos {k} (h : 0 < k) (x) : Eval.round x k = Ints.round x k := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 h; exact round_eq ..

/-! ## Norms -/
def flagOf (told unsigned : Bool) : Flag := if told then if unsigned then .symmetric else .signed else .none
theorem saturates_eq {f : Clamped} {told u} (h : f.flag = flagOf told u) (y) : f.saturates y = (told && halved y (f.bits - f.saturatingBits) f.saturatingBits u) := by
  have : (0 : ℤ) < 2 ^ (f.saturatingBits - 1) := by positivity
  simp only [Clamped.saturates, Clamped.clamp, halved, h, clamp_eq]; generalize (_ / _ : ℤ) = e
  cases told <;> cases u <;> simp [flagOf, le_abs]; rw [Bool.eq_iff_iff]; simp; omega
structure NormIs (told : Bool) (n : RMSNorm) (s : Scale) : Prop where
  (eps : n.eps = s.eps) (target : n.targetNorm * 2 ^ n.shift = s.target) (shift : n.shift = s.shift) (top : n.out.saturatingBits = s.top) (plain : s.less = 0 ∧ s.lower = 0)
  (code : n.code.coding = s.coding) (bits : n.out.bits = n.code.bits + 3) (flag : n.out.flag = flagOf told s.unsigned)
/-- A line of weights, as one row. -/
def flat (K : Ten.Coding) (D : ℕ) (w : List ℕ → ℤ) (k : ℕ) : ℤ := w [k / columns K D, k % columns K D]
structure RowIs (told : Bool) (D : ℕ) (x : Row) (X : Input) : Prop where
  (residual : x.residual.get = X.V) (x' : x.x.get = X.x) (code : x.code.coding = X.coding) (bytes : x.bytes = x.code.bytes D (X.code · / 8)) (behind : X.behind = 0) (clamped : x.clamped = (told && X.halved))
theorem bytes_get (code : ByteCode) (D n k) : code.bytes D n k = Says.Ints.feature code.coding D n (k / columns code.coding D) (k % columns code.coding D) := by
  have w (x) (l : List ℤ) : onBits l x = Spec.weigh (Spec.bit x) 0 l := by have := weigh_eq (Spec.bit x) l 0; simp only [zero_add] at this; exact this
  cases code <;> simp [ByteCode.bytes, Says.Ints.feature, columns, ByteCode.tables_eq, ByteCode.coding, Ten.Coding.parts, Ints.Code.feature, w, sum_range_succ]
theorem dot_line (code : ByteCode) (D n) (w : List ℕ → ℤ) : let F := code.bytes D n; dot F.size F (flat code.coding D w) = Says.Ints.line code.coding D .none n w := by
  have : (code.bytes D n).size = code.coding.features * columns code.coding D := by cases code <;> rfl
  simp only [dot, this, bytes_get, flat]; exact split _ _ fun j c => Says.Ints.feature code.coding D n j c * w [j, c]
theorem RowIs.line {told D x X} (h : RowIs told D x X) (w) : dot x.bytes.size x.bytes (flat X.coding D w) = X.line D .none w := by rw [h.bytes, ← h.code, dot_line, h.code]; rfl
theorem normed_is {told n s D} {V : Vec ℤ} {z : Stream} (h : NormIs told n s) (e : V.get = z.V) (b : z.behind = 0) : RowIs told D (n.apply D V) (normed (Says.Ints.norm false) D s z) := by
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7, h8, h9⟩ := h; have h8' := h8.trans (congrArg (· + 3) (n.code.bits_eq.trans (congrArg _ h7)))
  have c (y) : n.out.clamp y = Ints.clamp y (s.coding.bits + 3 - s.top) s.top := by rw [Clamped.clamp, clamp_eq, h8', h4]
  refine ⟨e, funext fun k => ?_, h7, ?_, b, ?_⟩ <;> simp only [RMSNorm.apply, normed, Says.Ints.Input.x, Ten.halfSteps, Ten.sixteenths, Says.Ints.norm, Option.any, vec_get, dot, saturates_eq h9, c, e, h1, h2, h4, h5, h8', Nat.sub_zero, pow_zero, one_mul,
    Bool.false_eq_true, if_false, Int.ediv_one] <;> rw [h3]
  · norm_num
  · rfl
  · cases told <;> simp
/-- The carry, if what the cap takes off has room in the bits that the rules count. -/
theorem carried {told n s D} {V : Vec ℤ} {z : Stream} (h : NormIs told n s) (g : n.residualGain = some s.gain) (e : V.get = z.V) :
    let X := normed (Says.Ints.norm false) D s z; let u := Ints.round (s.gain * (Int.sqrt (∑ c ∈ range D, z.V c * z.V c + s.eps) + 1)) 32
    (n.apply D V).carry = X.carry ∧ (u < 2 ^ s.spill → (n.apply D V).capped = decide (X.capped ≠ 0)) := by
  intro X u
  have some (x : ℤ) (k) : ∑ j ∈ range k, Spec.bit x j ≠ 0 ↔ x % 2 ^ k ≠ 0 := not_congr <| by
    rw [← Spec.spell_bit, Spec.spell, sum_eq_zero_iff_of_nonneg fun j _ => by unfold Spec.bit; omega, sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (by positivity) (by unfold Spec.bit; omega)]; simp
  simp only [X, RMSNorm.apply, normed, Says.Ints.norm, Option.any, g, Option.elim, dot, e, h.eps, h.plain, round_pos (show 0 < 32 by omega), Bool.false_eq_true, if_false, Nat.sub_zero, some, true_and, decide_eq_decide]
  intro lt; have : (0 : ℤ) < 2 ^ s.spill := by positivity
  change _ ≤ u ↔ (u - min u _) % _ ≠ 0
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-! ## Neurons -/
structure MlpIs (K : Ten.Coding) (D : ℕ) (m : MLP) (W : MLPWeights) (M : Says.Ints.Half) (rule : Neurons) (e : ℕ) : Prop where
  (count : m.hidden = rule.count) (shift : m.shift = M.shift ∧ 0 < M.shift)
  groups : ∀ n < m.hidden, m.downScale.getD (n / 128) 0 = M.times (n / 128) ∧ ∀ x, m.act.at (n / 128) (m.gateScale.getD (n / 128) 0 * x) = M.curve (n / 128) x
  lines : ∀ n < m.hidden, (W.gate n).get = flat K D (M.gate e n) ∧ (W.up n).get = flat K D (M.up e n) ∧ ∀ c, W.down c n = M.down e c n
theorem MlpIs.adds {K D m W M rule e} (h : MlpIs K D m W M rule e) {F : Vec ℤ} {sum} (k : ∀ w, dot F.size F (flat K D w) = sum w) : (m.apply W D F).get = M.adds rule sum e := funext fun c => by
  simp only [MLP.apply, vec_get, Says.Ints.Half.adds, Says.Ints.Half.neuron, ← h.count]
  exact sum_congr rfl fun n p => by have p := mem_range.1 p; simp only [vec_get, h.groups n p, h.lines n p, k, h.shift.1, round_pos h.shift.2]
def second (D : Neurons) (E : Option StatementLanguage.Experts) : StatementLanguage.Block := Says.Ints.block (.dense D :: E.toList.map .experts)
structure FeedIs (width : ℕ) (B : FeedForward) (own : MLPWeights) (router : Mat ℤ) (experts : Vec MLPWeights) (L : Says.Ints.Layer) (D : Neurons) (E : Option StatementLanguage.Experts) : Prop where
  (keep : B.residual.scale = L.keep) (gain : L.gain 1 = 1) (own : MlpIs (L.norm 1).coding width B.mlp own (L.half 0) D 0 ∧ D.inputBias = .none) (kind : B.routed.isSome = E.isSome)
  routed : ∀ R ∈ B.routed, ∀ e ∈ E, (R.experts = e.router.experts ∧ 0 < R.experts ∧ e.expert.inputBias = .none) ∧ (R.gate.at = L.route.curve ∧ R.gate.outBits + 4 = L.route.cut ∧ L.route.narrow = false) ∧
    ∀ j < R.experts, (router j).get = L.route.lines j ∧ MlpIs (L.norm 1).coding width R.expert (experts j) (L.half 1) e.expert j
theorem first_congr {f g : ℕ → ℤ} : ∀ {n}, (∀ k ≤ n, f k = g k) → Ints.first f n = Ints.first g n
  | 0, _ => rfl | n + 1, h => by
    have e := first_congr fun k m => h k (Nat.le_succ_of_le m); simp only [Ints.first, e, h _ le_rfl, h _ (Nat.le_succ_of_le (Ints.first_is g n).1)]
theorem FeedIs.feeds {told a N i B own router experts D E x t} {X : ℕ → Input} (h : FeedIs a.width B own router experts (Numbers.layer N i) D E) (r : RowIs told a.width x (X t)) (k : (X t).coding = ((N.layer i).norm 1).coding) :
    ∃ V : Vec ℤ, B.apply own router experts a.width x = B.residual.norm.apply a.width V ∧ V.get = (Says.Ints.after a N ⟨i, 1⟩ (second D E) X t).V := by
  refine ⟨_, rfl, funext fun c => ?_⟩
  have o := h.own.1.adds (F := x.bytes) (sum := (X t).line a.width .none) fun w => k ▸ r.line w
  have kind := h.kind; have routed := h.routed
  cases e : B.routed <;> cases E <;> simp only [e, Option.isSome, reduceCtorEq, Bool.false_eq_true, Bool.true_eq_false] at kind routed
  · simp [Says.Ints.after, Says.Ints.rules, second, Says.Ints.block, o, h.keep, h.gain, h.own.2, r.residual, r.behind]
  rename_i R E; obtain ⟨⟨n, p, b⟩, ⟨g, cut, nar⟩, all⟩ := routed R rfl E rfl
  have lo (j) (m : j ≤ R.experts - 1) : dot a.width x.x (router j) = (N.layer i).route.logit a.width (X t) j := by rw [(all j (by omega)).1, r.x']; rfl
  have best := first_congr lo; have lt := (Ints.first_is ((N.layer i).route.logit a.width (X t)) (R.experts - 1)).1
  simp only [Option.elim, vec_get, first_eq, best, lo _ lt, o]
  rw [(all _ (by omega)).2.adds (sum := (N.layer i).route.sum a.width .none (X t) _) fun w => by
    rw [← k, ← r.code, dot_line, Says.Ints.Route.sum, nar, g, cut, r.x', ByteCode.bits_eq, r.code]; simp only [round_pos (show 0 < (N.layer i).route.cut by omega)]; rfl]
  simp [Says.Ints.after, Says.Ints.rules, second, Says.Ints.block, Says.Ints.experts, h.keep, h.gain, h.own.2, r.residual, r.behind, n, b, add_assoc]
end KL.Eval.Transformer
