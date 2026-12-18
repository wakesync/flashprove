-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatTransformerAttend.lean: Attention against the rules of KL/Says*. -/
import KL.SeatTransformerKit
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Says
open Says.Ints (Scale Input Stream normed halved columns paired group querySum keySum valueSum)
local notation "Mixer" => StatementLanguage.Attention
/-- Head n of the text among those of the rules, and entry e as π e. -/
def among (K G n : ℕ) : ℕ := G * (n % K) + n / K
theorem among_parts {K G n} (h : n < K * G) : among K G n / G = n % K ∧ among K G n % G = n / K := by
  have k : n / K < G := Nat.div_lt_of_lt_mul h; rw [among, Nat.mul_add_div (Nat.zero_lt_of_lt k), Nat.mul_add_mod, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]; exact ⟨rfl, rfl⟩
theorem sum_among (K G) (f : ℕ → ℤ) : ∑ n ∈ range (K * G), f (among K G n) = ∑ n ∈ range (K * G), f n := by
  have a := split G K fun g h => f (G * h + g); have b := split K G fun h g => f (G * h + g); simp only [Nat.div_add_mod] at b
  rw [b, sum_comm, ← a, mul_comm]; rfl
structure AttnIs (told : Bool) (rows : ℕ) (A : Attention) (W : AttentionWeights) (E : WeightedEnds) (S : Mixer) (N : Says.Ints.Numbers) (l : ℕ) (Y : Way) (G : ℕ) (π : ℕ → ℕ) : Prop where
  (heads : A.heads = A.kvHeads * G ∧ S.heads = A.kvHeads * G ∧ S.keyHeads = A.kvHeads ∧ S.size = 128) (group : ∀ n, group S n = n / G)
  (plain : S.firstIsWeight = true ∧ S.queryBias = .none ∧ S.keyBias = .none ∧ S.valueBias = .none ∧ (N.layer l).heads.fine = false)
  (perm : ∀ f : ℕ → ℤ, ∑ e ∈ range 128, f (π e) = ∑ e ∈ range 128, f e) (onto : ∀ p : ℕ → Prop, (∃ e < 128, p (π e)) ↔ ∃ e < 128, p e)
  turn : ∀ t < rows, ∀ T h n (y : Vec ℤ) y', (∀ e < 128, y (128 * h + e) = y' (π e)) → ∀ e < 128, rotate (A.pos.map (·.angles E.nearestAngles T)) t y (128 * h + e) = Says.Ints.turned S N l (Y.turn t) n y' (π e)
  queries : let H := (N.layer l).heads; let K := ((N.layer l).norm 0).coding; ∀ n < A.heads, let m := among A.kvHeads G n; A.pvScale.getD n 0 = H.scale m ∧ ∀ e < 128,
    (W.q (128 * n + e)).get = flat K E.dModel (H.q m (π e)) ∧ (A.qScale.getD n []).getD (e % 64) 0 = H.qScale m (paired S.position (π e)).1 ∧ ∀ c, W.out c (128 * n + e) = H.out c m (π e)
  keys : let H := (N.layer l).heads; let K := ((N.layer l).norm 0).coding; ∀ n < A.kvHeads, ∀ e < 128, ((W.k (128 * n + e)).get = flat K E.dModel (H.k n (π e)) ∧ W.firstK (128 * n + e) = H.firstKey n (π e)) ∧
    ((W.v (128 * n + e)).get = flat K E.dModel (H.v n (π e)) ∧ W.firstV (128 * n + e) = H.firstValue n (π e)) ∧ (A.kScale.getD n []).getD (e % 64) 0 = H.kScale n (paired S.position (π e)).1
  shifts : let H := (N.layer l).heads; (A.qShift = H.qShift ∧ A.kShift = H.kShift ∧ A.vShift = H.value.shift ∧ A.pvShift = H.shift) ∧ 0 < H.qShift ∧ 0 < H.kShift ∧ 0 < H.value.shift ∧ 0 < H.shift
  numbers : let H := (N.layer l).heads; A.scoreScale = H.boost ∧ A.outScale = (N.layer l).gain 0 ∧ A.softmax.curve.at = H.curve ∧ A.v = ⟨H.value.bits, H.value.top, flagOf told false⟩
  late : ∀ t < rows, (A.temperature.elim (1, 0) fun T => (T.at t, 11)) = Y.late t
  start : ∀ t, (A.mask.elim 0 fun n => t - t % n) = Y.start t
  several : ∀ t < rows, (A.softmax.blockwise.filter fun B => B.chunk ≤ t ∧ B.block ≤ t - Y.start t).isSome = Y.several t
  joined : ∀ B ∈ A.softmax.blockwise, ∀ t, Y.several t → B.block = Y.block ∧ 2 ^ (A.softmax.curve.shift + 1) = Y.step ∧ (B.rescaleFactors.getD · 0) = Y.share ∧ B.rescaleBits + B.guardBits = Y.more
theorem parts (h e) (m : e < 128) : (128 * h + e) / 128 = h ∧ (128 * h + e) % 128 = e ∧ (128 * h + e) % 64 = e % 64 := by omega
namespace AttnIs
variable {told rows A W E S N l Y G π} (h : AttnIs told rows A W E S N l Y G π) {x : Vec Row} {X : ℕ → Input} {t T : ℕ} (lt : t < rows) (r : RowIs told E.dModel (x t) (X t)) (k : (X t).coding = ((N.layer l).norm 0).coding)
include h r k
theorem sums {n e} (hn : n < A.kvHeads) (he : e < 128) : (if t = 0 then W.firstV (128 * n + e) else dot (x t).bytes.size (x t).bytes (W.v (128 * n + e))) = valueSum S E.dModel N l X t n (π e) := by
  simp only [valueSum, h.plain, h.keys n hn e he, ← k, r.line, true_and, Bool.false_eq_true, if_false]
theorem value {n e} (hn : n < A.kvHeads) (he : e < 128) : (A.value W x t).1 (128 * n + e) = (N.layer l).heads.value.of (valueSum S E.dModel N l X t n (π e)) := by
  simp only [Attention.value, vec_get, h.sums r k hn he, h.numbers, h.shifts, round_pos h.shifts.2.2.2.1, Clamped.clamp, clamp_eq]; rfl
theorem halves : (A.value W x t).2 = (told && Says.Ints.valuesHalved S E.dModel N l (fun _ => X t) t) := by
  have s (n e) : valueSum S E.dModel N l (fun _ => X t) t n e = valueSum S E.dModel N l X t n e := rfl
  simp only [Attention.value, Says.Ints.valuesHalved, vec_get, saturates_eq (congrArg (·.flag) h.numbers.2.2.2), h.heads, s, ← h.onto fun e => halved (Ints.round (valueSum S E.dModel N l X t _ e) _ + _) _ _]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, h.numbers, h.shifts, round_pos h.shifts.2.2.2.1]
  refine ⟨fun ⟨n, a, b, c⟩ => ⟨b, n / 128, by omega, n % 128, by omega, ?_⟩, fun ⟨b, n, a, e, c, d⟩ => ⟨128 * n + e, by omega, b, by rwa [h.sums r k a c]⟩⟩
  rwa [← h.sums r k (by omega) (by omega), Nat.div_add_mod]
include lt
theorem query {n e} (hn : n < A.heads) (he : e < 128) : A.query W (A.pos.map (·.angles E.nearestAngles T)) x t (128 * n + e) = Y.query S E.dModel N l X t (among A.kvHeads G n) (π e) := by
  simp only [Attention.query, h.late t lt, vec_get, parts n e he, (h.queries n hn).2 e he, h.shifts, round_pos (Nat.add_pos_left h.shifts.2.1 _), Way.query]
  rw [h.turn t lt T n (among A.kvHeads G n) _ (querySum S E.dModel N l X t (among A.kvHeads G n)) (fun e he => by simp only [vec_get, querySum, h.plain, (h.queries n hn).2 e he, ← k, r.line]) e he]
theorem key {n e} (hn : n < A.kvHeads) (he : e < 128) : A.key W (A.pos.map (·.angles E.nearestAngles T)) x t (128 * n + e) = Y.key S E.dModel N l X t n (π e) := by
  simp only [Attention.key, vec_get, parts n e he, h.keys n hn e he, h.shifts, round_pos h.shifts.2.2.1, Way.key]
  rw [h.turn t lt T n n _ (keySum S E.dModel N l X t n) (fun e he => by simp only [vec_get, keySum, h.plain, h.keys n hn e he, ← k, r.line, true_and]) e he]
omit r k in
theorem attends (all : ∀ r ≤ t, RowIs told E.dModel (x r) (X r) ∧ (X r).coding = ((N.layer l).norm 0).coding) : ∃ V : Vec ℤ, (A.apply W E x t).1 = A.norm.apply E.dModel V ∧ (A.apply W E x t).2 = (A.value W x t).2 ∧
    ∀ c, V c = (x t).carry * (X t).x c + (N.layer l).gain 0 * Y.attention S E.dModel N l X t c := by
  refine ⟨_, rfl, rfl, fun c => ?_⟩
  have o : Y.start t ≤ t := by rw [← h.start]; cases A.mask <;> simp
  simp only [vec_get, vec_size, rows_get, (all t le_rfl).1.x', h.numbers, Way.attention, h.heads.2, dot]; refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
  have cut (f : ℕ → ℕ → ℤ) : ∑ n ∈ range (128 * A.heads), f (n / 128) (n % 128) * W.out c n = ∑ n ∈ range A.heads, ∑ e ∈ range 128, f n e * W.out c (128 * n + e) := by
    rw [← split A.heads 128 fun n e => f n e * W.out c (128 * n + e), mul_comm]; simp only [Nat.div_add_mod]
  rw [← sum_among A.kvHeads G, ← h.heads.1]; refine (cut fun n e => A.mix t _ _ _ n e).trans ?_
  refine sum_congr rfl fun n m => ?_; replace m := mem_range.1 m; refine .trans (sum_congr rfl fun e he => ?_) (h.perm _); replace he := mem_range.1 he
  rw [((h.queries n m).2 e he).2.2]; refine congrArg₂ (· * ·) ?_ rfl
  have j : n % A.kvHeads < A.kvHeads := Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by rw [h.heads.1, z] at m; omega)
  have g : Says.Ints.group S (among A.kvHeads G n) = n % A.kvHeads := (h.group _).trans (among_parts (h.heads.1 ▸ m)).1
  simp only [Attention.mix, weightedMean, Way.mixed, h.start, g, (h.queries n m).1, h.shifts, h.numbers]
  generalize ha : vec (t - Y.start t + 1) _ = a; generalize hs : (fun r => Y.score S E.dModel N l X t _ (Y.start t + r)) = s
  have same (r) (m' : r ≤ t - Y.start t) : a r = s r := by
    subst ha hs; simp only [vec_get, Way.score, dot, g, h.heads.2]; refine congrArg₂ (· * ·) rfl (.trans (sum_congr rfl fun e he => ?_) (h.perm _))
    rw [h.query lt (all t le_rfl).1 (all t le_rfl).2 m (mem_range.1 he), h.key (t := Y.start t + r) (by omega) (all _ (by omega)).1 (all _ (by omega)).2 j (mem_range.1 he)]
  have top {o n} (le : o + n ≤ t - Y.start t) : Ints.largest (fun r => a (o + r)) n = Ints.largest (fun r => s (o + r)) n := by
    rw [Ints.largest, Ints.largest, first_congr (g := fun r => s (o + r)) fun k m => same _ (by omega)]; exact same _ (by have := (Ints.first_is (fun r => s (o + r)) n).1; omega)
  have top₀ : Ints.largest a (t - Y.start t) = Ints.largest s (t - Y.start t) := by simpa using top (o := 0) (n := t - Y.start t) (by omega)
  have P : (A.softmax.weights t (t - Y.start t) a).2 = (if Y.several t then Y.more else 0) ∧ ∀ r ∈ range (t - Y.start t + 1), (A.softmax.weights t (t - Y.start t) a).1 r =
      if Y.several t then Joined.weight (N.layer l).heads.curve Y.step Y.share Y.block (t - Y.start t) s r else (N.layer l).heads.curve (Ints.largest s (t - Y.start t) - s r) := by
    have z := h.several t lt; unfold Softmax.weights; revert z
    cases b : A.softmax.blockwise.filter _ <;> intro z <;> simp only [← z, Option.isSome, if_true, Bool.false_eq_true, if_false, vec_get, largest_eq, top₀, h.numbers, true_and]
    · exact fun r m => by rw [same r (Nat.le_of_lt_succ (mem_range.1 m))]
    obtain ⟨b1, b2, b3, b4⟩ := h.joined _ (Option.filter_eq_some_iff.1 b).1 t z.symm
    refine ⟨b4, fun r m => ?_⟩; have m := Nat.le_of_lt_succ (mem_range.1 m); have := Nat.mul_div_le r Y.block
    simp only [Joined.weight, Joined.steps, Joined.best, b1, b2, ← b3, same r m]; rw [top (by omega)]
  simp only [blend, vec_get, total, dot, P.1, sum_congr rfl P.2, round_pos (Nat.add_pos_left h.shifts.2.2.2.2 _)]
  refine congrArg₂ Ints.round (congrArg₂ (· * ·) rfl (sum_congr rfl fun r m => ?_)) rfl
  have := mem_range.1 m; rw [P.2 r m, h.value (t := Y.start t + r) (all _ (by omega)).1 (all _ (by omega)).2 j he]
end AttnIs
end KL.Eval.Transformer
