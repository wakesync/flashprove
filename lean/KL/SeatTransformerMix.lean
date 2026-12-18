-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatTransformerMix.lean: the three forms of attention in KL/Says* are one. -/
import KL.SaysReachInts
namespace KL.Eval.Transformer
open Finset Says Says.Ints
open KL.Ints (largest)
open StatementLanguage hiding Model
/-- Where angles are read, the factor on queries with its bits, the first key, and how blocks of keys are joined. -/
structure Way where
  (turn start : ℕ → ℕ) (late : ℕ → ℤ × ℕ) (several : ℕ → Bool) (step : ℤ) (share : ℕ → ℤ) (block more : ℕ)
def blend (curve : ℤ → ℤ) (several : Bool) (step : ℤ) (share : ℕ → ℤ) (block more : ℕ) (scale : ℤ) (shift m : ℕ) (s v : ℕ → ℤ) : ℤ :=
  let P r := if several then Joined.weight curve step share block m s r else curve (largest s m - s r); let f := if several then more else 0; let total := ∑ r ∈ range (m + 1), P r
  Ints.round ((2 * (scale * 2 ^ f) + total) / (2 * total) * ∑ r ∈ range (m + 1), P r * v r) (shift + f)
namespace Way
variable (Y : Way) (A : Attention) (width : ℕ) (N : Numbers) (l : ℕ) (X : ℕ → Input) (t : ℕ)
local notation "H" => Layer.heads (Numbers.layer N l)
def query (n e : ℕ) : ℤ := Ints.round ((H).qScale n (paired A.position e).1 * ((Y.late t).1 * Says.Ints.turned A N l (Y.turn t) n (querySum A width N l X t n) e)) ((H).qShift + (Y.late t).2)
def key (n e : ℕ) : ℤ := Ints.round ((H).kScale n (paired A.position e).1 * Says.Ints.turned A N l (Y.turn t) n (keySum A width N l X t n) e) (H).kShift
def score (n r : ℕ) : ℤ := (H).boost * ∑ e ∈ range A.size, Y.query A width N l X t n e * Y.key A width N l X r (group A n) e
def mixed (n e : ℕ) : ℤ := blend (H).curve (Y.several t) Y.step Y.share Y.block Y.more ((H).scale n) (H).shift (t - Y.start t) (Y.score A width N l X t n <| Y.start t + ·)
  fun r => (H).value.of (valueSum A width N l X (Y.start t + r) (group A n) e)
def attention (c : ℕ) : ℤ := ∑ n ∈ range A.heads, ∑ e ∈ range A.size, Y.mixed A width N l X t n e * (H).out c n e
end Way
def plain : Way := ⟨id, 0, fun _ => (1, 0), fun _ => false, 0, 0, 0, 0⟩
theorem plain_eq {A width N l X t} (near : (Numbers.layer N l).heads.near = 1) (h : (A.queryNorm = none ∧ A.keyNorm = none) ∧ A.mixedScores = false ∧ A.mask = {}) : (attention A width N l X t).sum = plain.attention A width N l X t := by
  have s (n) : Says.Ints.score A width N l X t n = plain.score A width N l X t n := funext fun r => by
    simp only [plain, Says.Ints.score, Says.Ints.product, Way.score, Says.Ints.query, Says.Ints.key, Way.query, Way.key, headNorm, h, Option.isSome_none, Bool.false_eq_true, if_false, reduceCtorEq, sub_zero, one_mul, add_zero, id]
  funext c; simp only [attention, Way.attention, Says.Ints.mixed, Way.mixed, s, blend, near]; generalize plain.score A width N l X t = S
  simp [plain]
theorem seen {A : Attention} {t n} (far : Bool) (mk : A.mask = { span := if far then .all else .chunk n }) (f : ℕ → ℤ) : let o := if A.mask.span = .all then 0 else t - t % n
    ∑ r ∈ range (t + 1) with A.mask.sees t r, f r = ∑ r ∈ range (t - o + 1), f (o + r) := by
  intro o; have : o ≤ t := by simp only [o]; split <;> omega
  rw [show t - o + 1 = t + 1 - o by omega, ← sum_Ico_eq_sum_range]; refine sum_congr ?_ fun _ _ => rfl
  ext r; simp only [o, mk]; cases far <;> simp [Mask.sees, Span.sees]; omega
def chunks (A : Attention) (N : Menu.Chunks.Numbers) : Way := let o t := if A.mask.span = .all then 0 else t - t % 8192
  ⟨(· % 8192), o, fun t => A.queryFactor.elim (1, 0) fun f => (N.factor ((t + f.offset) / f.step), N.bits), fun t => 8192 ≤ t ∧ 2048 ≤ t - o t, N.step, N.share, 2048, N.live + N.finer⟩
theorem chunks_eq {A width} {N : Menu.Chunks.Numbers} {l X t} (near : (N.layer l).heads.near = 1) (far : Bool) (mk : A.mask = { span := if far then .all else .chunk 8192 }) (still : A.queryFactor.isSome → A.position = .none) :
    Menu.Chunks.attention A width N l X t = (chunks A N).attention A width N.toNumbers l X t := by
  have q (n e) : Menu.Chunks.query A width N l X t n e = (chunks A N).query A width N.toNumbers l X t n e := by
    unfold Menu.Chunks.query Way.query chunks; revert still; cases A.queryFactor <;> simp +contextual [Says.Ints.turned, paired]
  funext c
  simp only [Menu.Chunks.attention, Way.attention, Menu.Chunks.mixed, Way.mixed, blend, Menu.Chunks.score, Way.score, q, seen far mk, near, one_mul, mul_one, Nat.add_sub_cancel_left]
  simp only [chunks, decide_eq_true_eq]; rfl
def joined (A : Attention) (N : Joined.Numbers) (l : ℕ) : Way := let o t := if A.mask.span = .all then 0 else t - t % Joined.chunk A
  ⟨(· % Joined.chunk A), o, fun t => A.queryFactor.elim (1, 0) fun f => (N.factor ((t + f.offset) / f.step), N.bits), fun t => (N.joins l ∧ Joined.chunk A ≤ t) ∧ N.keys ≤ t - o t, N.step l, N.share l, N.keys, N.live l + N.finer l⟩
theorem round_scaled (x : ℤ) (k j) : Ints.round (2 ^ j * x) (k + 1 + j) = Ints.round x (k + 1) := by
  rw [Ints.round, Ints.round, show k + 1 + j - 1 = j + k by omega, show k + 1 + j = j + (k + 1) by omega, pow_add, pow_add 2 j, ← mul_add, Int.mul_ediv_mul_of_pos _ _ (by positivity)]; rfl
theorem one_block {curve step share block m s r} (lt : m < block) (hr : r ≤ m) (p : 0 < step) : Joined.weight curve step share block m s r = share 0 * curve (largest s m - s r) := by
  have e : Joined.steps step block m s r = 0 := by
    simp only [Joined.steps, Joined.best, Nat.div_eq_of_lt (hr.trans_lt lt), mul_zero, zero_add, Nat.sub_zero, min_eq_left (Nat.le_sub_one_of_lt lt), sub_self, zero_sub]
    exact Int.toNat_eq_zero.2 (Int.ediv_nonpos_of_nonpos_of_neg (by omega) p)
  simp [Joined.weight, e]
theorem joined_eq {A width} {N : Joined.Numbers} {l X t} (near : (N.layer l).heads.near = 1) (far : Bool) (mk : A.mask = { span := if far then .all else .chunk (Joined.chunk A) })
    (first : N.joins l → N.share l 0 = 2 ^ N.live l ∧ 0 < N.step l) (shift : 0 < (N.layer l).heads.shift) : Joined.attention A width N l X t = (joined A N l).attention A width N.toNumbers l X t := by
  have q (n e) : Joined.query A width N l X t n e = (joined A N l).query A width N.toNumbers l X t n e := by
    unfold Joined.query Way.query joined; cases A.queryFactor <;> simp
  funext c; refine sum_congr rfl fun n _ => sum_congr rfl fun e _ => congrArg (· * _) ?_
  have s : Joined.score A width N l X t n = (joined A N l).score A width N.toNumbers l X t n := by funext r; simp only [Joined.score, Way.score, q]; rfl
  simp only [Joined.mixed, Way.mixed, blend, s, seen far mk, near, one_mul, mul_one, Nat.add_sub_cancel_left]
  generalize (joined A N l).score A width N.toNumbers l X t n = S
  simp only [joined, decide_eq_true_eq]; generalize (if A.mask.span = .all then 0 else _) = o
  by_cases j : N.joins l ∧ Joined.chunk A ≤ t; swap; · simp [j]
  by_cases k : t - o < N.keys; swap; · simp [j, k, not_lt.1 k]
  obtain ⟨z, p⟩ := first j.1; obtain ⟨h, e⟩ := Nat.exists_eq_add_one.2 shift
  have sum (v : ℕ → ℤ) : ∑ r ∈ range (t - o + 1), Joined.weight (N.layer l).heads.curve (N.step l) (N.share l) N.keys (t - o) (S <| o + ·) r * v r = 2 ^ N.live l * ∑ r ∈ range (t - o + 1), (N.layer l).heads.curve (largest (S <| o + ·) (t - o) - S (o + r)) * v r := by
    rw [mul_sum]; exact sum_congr rfl fun r m => by rw [one_block k (Nat.le_of_lt_succ (mem_range.1 m)) p, z, mul_assoc]
  have one := sum 1; simp only [Pi.one_apply, mul_one] at one
  simp only [j, k, not_le.2 k, and_self, and_false, if_true, if_false, one, sum, add_zero, pow_zero, mul_one, e]
  rw [show ∀ a T : ℤ, (2 * (a * 2 ^ N.live l) + 2 ^ N.live l * T) / (2 * (2 ^ N.live l * T)) = (2 * a + T) / (2 * T) from fun a T => by
    rw [← Int.mul_ediv_mul_of_pos (2 * a + T) (2 * T) (show (0 : ℤ) < 2 ^ N.live l by positivity)]; congr 1 <;> ring, mul_left_comm, round_scaled]
end KL.Eval.Transformer
