-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PublicTest
import Statements.PublicNearness
import KL.ReadTen
import Proofs.Facts.BlockwiseKit
import Proofs.Facts.TablesKit

/-! The implementation's tests on public numbers give the page's conditions. -/

open KL KL.Eval KL.Eval.Int KL.Says Finset Statements KL.Eval.Transformer
namespace Proofs.Facts

theorem close {f R} (h : IsCloseSilu f R) : IsCloseToSilu f R := by
  have slope : KL.Says.siluSlope = deriv fun t => t * Real.sigmoid t := funext fun t => by
    have := ((hasDerivAt_id t).mul (Real.hasDerivAt_sigmoid t)).deriv
    refine .trans ?_ this.symm
    simp only [KL.Says.siluSlope, Real.sigmoid_def, one_div, id, one_mul]
  have is : KL.Says.silu = fun t => t * Real.sigmoid t := funext fun t => by rw [KL.Says.silu, Real.sigmoid_def, div_eq_mul_inv]
  obtain ⟨n, v, σ, γ, a, b, ⟨p, q, r, s, m⟩, fine, k⟩ := h
  rw [slope, is] at k; rw [is] at s m
  have eighth (x : ℤ) (hx : |x| ≤ R) : |f x / v - x / n * Real.sigmoid (x / n)| ≤ 1 / 8 := (s x hx).trans (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))
  exact ⟨⟨n, v, p, by exact_mod_cast r, q, eighth, m⟩, n, v, σ, γ, a, b, ⟨p, r, q⟩, fine, fun x hx => ⟨le_min (eighth x hx) (k x hx).1, (k x hx).2.1, fun y hy => ((k x hx).2.2 y hy).1⟩⟩

theorem curves {M : MLP} {s} (h : (M.rules s).Hold) (ok : siluOk M.ten M.gateUp.maxSum) {n} (lt : n < M.hidden) :
    IsCloseToSilu (fun x => M.act.at (n / 128) (M.gateScale.getD (n / 128) 0 * x)) M.gateUp.maxSum := by
  have f := M.facts h
  simp only [MLP.rules, Rules.Hold, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at h; obtain ⟨-, b, c, d, g, -⟩ := h
  have lt : n / 128 < M.hidden / 128 := by omega
  generalize n / 128 = j at *
  have y := c.2 _ (List.getElem_mem (c.1 ▸ lt))
  convert close (silu_of ok (g := j) (by omega)) using 2 with x
  rw [d, Activation.at, piece_eq _ M.gateScale[j]]
  simp [Ten.Half.group, MLP.ten, c.1, g.1, lt, PiecewiseCurve.ten, y.1.le]

theorem line_le [Ten.Dims] {N : RMSNorm} {C : CodedLinear} {rows M r} {n : ℕ → ℤ} (take : C.Takes N Ten.Dims.width 1 rows M) (lt : r < rows)
    (inp : Ten.Input N.code.coding N.ten.reach n) : let F := N.code.bytes Ten.Dims.width n; |dot F.size F (M r)| ≤ C.maxSum := by
  intro F
  let w : List ℕ → ℤ := fun l => M r (N.code.places Ten.Dims.width * l.getD 0 0 + l.getD 1 0)
  have line : Int.Line N.code (M r) w [] := fun k _ => by simp [w, Nat.div_add_mod]
  have flat : Transformer.flat N.code.coding Ten.Dims.width w = M r := funext fun k => by
    have : Says.Ints.columns N.code.coding Ten.Dims.width = N.code.places Ten.Dims.width := by cases N.code <;> rfl
    simp [Transformer.flat, w, this, Nat.div_add_mod]
  have e := Transformer.dot_line N.code Ten.Dims.width n w
  rw [flat, Says.Ints.line_eq] at e
  have cap := (take.2 r lt).1
  rw [line.inner line, Ten.Allowed.inner_eq, show C = ⟨C.weights, C.maxSum, C.nonlinearityBound⟩ from rfl, cap_eq] at cap
  rw [show dot F.size F (M r) = _ from e]
  refine inp.sum (by simp only [RMSNorm.ten]; positivity) ?_ (by positivity)
  simpa only [Ints.Capped, Ten.Coding.cap, Conditions.codedCap, (Ten.Allowed.gauge_eq _).2, N.code.coding.sizes.1, sq, List.nil_append] using cap

theorem inputs [Ten.Dims] {N : RMSNorm} (bits : N.out.bits = N.code.bits + 3) (ok : N.ten.ok (N.code.bits + 3)) (V : Vec ℤ) :
    let X := N.apply Ten.Dims.width V
    X.code = N.code ∧ ∃ code : ℕ → ℤ, X.bytes = N.code.bytes Ten.Dims.width (code · / 8) ∧ Ten.Input N.code.coding N.ten.reach (code · / 8) ∧
      ∀ c, X.x c = Ten.halfSteps (N.code.coding.bits + 3) 0 (code c) := by
  rw [N.code.bits_eq] at ok
  have o := of_decide_eq_true ok
  refine ⟨rfl, N.ten.code (N.code.coding.bits + 3) V, ?_, (Ten.Norm.lengths ok (by omega)).1, fun c => ?_⟩ <;>
  simp only [RMSNorm.apply, Ten.Norm.code, Ten.Norm.length, RMSNorm.ten, Ten.halfSteps, Ten.sixteenths, Clamped.clamp, clamp_eq, bits, N.code.bits_eq, vec_get, dot, Nat.sub_zero, pow_zero, one_mul, Int.ediv_one]
  · rfl
  · push_cast; ring

theorem gate {S : SigmoidTable} (h : testGate S) : IsNearSigmoid S.outBits S.at ∧ ∀ x, 0 ≤ S.at x ∧ S.at x ≤ 2 ^ S.outBits := by
  have e : S.at = S.curve.1.value S.curve.2 := funext fun x => curve_eq ..
  simp only [testGate, Bool.and_eq_true, List.all_cons, List.all_nil, and_true] at h
  rw [e]; exact ⟨nearSigmoid (sigmoid_of h.1), fun x => (Ints.Curve.everywhere ⟨h.2.1, h.2.2.1, h.2.2.2⟩ _).2 _ (.head _)⟩

theorem total_pos {f step G n score t} (pos : 0 < n) (h : Joined.IsJoined f step G n) :
    0 < ∑ r ∈ Finset.range (t + 1), Joined.weight f step G n t score r := by
  obtain ⟨⟨wide, ⟨⟨p, -⟩, falls⟩, g⟩, keys⟩ := h
  obtain ⟨a, b, c, l⟩ := g.ratio
  have up : 0 < step := by rw [le_div_iff₀ l] at wide; exact_mod_cast (show (0 : ℝ) < step by linarith)
  obtain ⟨⟨j, first, e⟩, -⟩ := largest_at score t
  refine Finset.sum_pos' (fun r m => mul_nonneg (g.2 _).1 (falls _ (sub_nonneg.2
    (Joined.steps_is pos up (Nat.le_of_lt_succ (Finset.mem_range.1 m))).1)).1.1) ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le first), ?_⟩
  have k := (abs_le.1 ((keys score t).1 _ first)).1
  rw [← largest_eq] at k
  simp only [e, sub_self, Int.cast_zero, neg_zero, zero_div, Real.exp_zero] at k
  have := pow_le_one₀ (n := Joined.steps step n t score j) (show (0 : ℝ) ≤ G 1 / G 0 by linarith) (by linarith)
  have : (1 : ℝ) / G 0 ≤ 1 / 2 ^ 22 := one_div_le_one_div_of_le (by norm_num) a
  have q : (0 : ℝ) < G 0 * f 0 := mul_pos (by linarith) (by exact_mod_cast p)
  exact Int.cast_pos.1 ((div_pos_iff_of_pos_right q).1 (by linarith))

theorem faint {A : Attention} {c} (h : testAttention A c) : HasBoundedLostWeight A c := by
  simp only [testAttention, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨formed, tail⟩, scale⟩, rest⟩ := h
  have soft := soft_eq formed 0
  have within {n t} (k : (decide (c ≤ n) || A.mask.any fun N => 0 < N ∧ N ≤ n) = true) (lt : t < c) : t - (A.mask.elim 0 fun N => t - t % N) < n := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true] at k
    obtain k | ⟨N, e, p, q⟩ := k; · omega
    rw [e]; have := Nat.mod_lt t p; have := Nat.mod_le t N; simp only [Option.elim]; omega
  refine ⟨⟨soft.1 ▸ nearExp (tail_of tail), scale⟩, fun t lt => ⟨fun no => ?_, fun B e ⟨late, wide⟩ => ?_⟩⟩
  · cases e : A.softmax.blockwise with
    | none => rw [e] at rest; exact within rest lt
    | some B =>
      rw [e] at rest; simp only [Option.elim, Bool.and_eq_true, decide_eq_true_eq] at rest
      have := no B e; simp only [not_and_or, not_le] at this; omega
  rw [Option.mem_def.1 e] at rest; simp only [Option.elim, Bool.and_eq_true, Bool.or_eq_true (a := _ || _), decide_eq_true_eq] at rest
  obtain ⟨-, none | ⟨⟨⟨pos, cells, top⟩, few⟩, join⟩⟩ := rest
  · exact absurd (within none lt) (not_lt.2 wide)
  have few := within few lt
  generalize t - (A.mask.elim 0 fun N => t - t % N) = m at *
  have J : Joined.IsJoined A.softmax.curve.at (2 ^ (A.softmax.curve.shift + 1)) (B.rescaleFactors.getD · 0) B.block := by
    have := Joined.joined_of pos join; rwa [← soft.1, soft.2.2.2 cells] at this
  have r := J.1.2.2.ratio
  have unit : Real.log (1 / ((B.rescaleFactors.getD 1 0 : ℝ) / B.rescaleFactors.getD 0 0)) = Real.log ((B.rescaleFactors.getD 0 0 : ℝ) / B.rescaleFactors.getD 1 0) := by rw [one_div, inv_div]
  refine ⟨⟨r.1, r.2.1, r.2.2.1, by rw [unit]; exact_mod_cast J.1.1⟩, fun score => ?_⟩
  have w : A.softmax.weights t m score = (vec (m + 1) (Joined.weight A.softmax.curve.at (2 ^ (A.softmax.curve.shift + 1)) (B.rescaleFactors.getD · 0) B.block m score), B.rescaleBits + B.guardBits) := by
    simp only [Softmax.weights, Option.mem_def.1 e, Option.filter, late, wide, and_self, decide_true, if_true, vec, largest_eq]; rfl
  obtain ⟨a, b⟩ := J.2 score m
  simp only [w, vec_get, unit, largest_eq, ← neg_sub (Ints.largest score m), Int.cast_neg]
  push_cast at a b ⊢
  have up : (0 : ℤ) < 2 ^ (A.softmax.curve.shift + 1) := by positivity
  refine ⟨fun j le => ⟨mul_nonneg (J.1.2.2.2 _).1 (J.1.2.1.2 _ (sub_nonneg.2 (Joined.steps_is pos up le).1)).1.1, (a j le).trans ?_⟩, b.trans_eq (congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ rfl) rfl), fun k lt => ?_⟩
  · have := pow_le_one₀ (n := Joined.steps (2 ^ (A.softmax.curve.shift + 1)) B.block m score j) (le_trans (by norm_num) r.2.1) (r.2.2.1.trans (by norm_num))
    linarith
  · simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have := Joined.divisor (H := { q := 0, k := 0, v := 0, firstKey := 0, firstValue := 0, qScale := 0, kScale := 0, qShift := 0, kShift := 0, shift := 0, fine := false, value := default, boost := 0, near := 1, curve := A.softmax.curve.at, scale := (A.pvScale.getD · 0), out := 0 })
    (heads := A.heads) (chunk := 8192) (score := score) pos ⟨le_rfl, soft.1 ▸ tail_of tail, zero_le_one, scale⟩ J top few k lt (total_pos pos J)
  convert this using 2; ring
end Proofs.Facts
