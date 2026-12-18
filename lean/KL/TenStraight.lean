-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenStraight.lean: lines read little of the strays, so their sums are near linear in the input. -/
import KL.TenLine
import KL.IntsBoundsOk
namespace KL.Ten
open Finset Function Spec
open Ints hiding Heads Norm Input word sixteenths
open Nemotron (each)
variable {S : Settings} {W : World} {K : Coding} {i : ℕ} {D : Data}
/-- What a line gives if features are exact multiples of the inputs, times half their range. -/
def along [Dims] (K : Coding) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ c ∈ range K.columns, ∑ p ∈ range K.parts.length, (n (K.columns * p + c) - 2 ^ (K.bits - 1)) * gauged K.gauge w p c
/-- By row across, the largest multiple in a feature, and the root of the row's bar. -/
def Coding.strays : Coding → List (ℤ × ℤ) | two => [(640, 11)] | three => [(432, 15)] | fine => [(896, 11)] | finest => [(512, 4), (1184, 5)] | split => []
def Coding.stray (K : Coding) : ℤ := (K.strays.map fun x => x.1 * x.2).sum
/-- **On any inputs, half the range times the line's sum is linear in them, but for so much a column.** -/
def Straight [Dims] (K : Coding) (times : ℤ) (w : List ℕ → ℤ) : Prop := K.bars ≠ [] → ∀ n : ℕ → ℤ, (∀ c < Dims.width, 0 ≤ n c ∧ n c < 2 ^ K.bits) → |2 ^ (K.bits - 1) * line K n w - along K n w| ≤ K.columns * (times * K.stray)
/-- A line along row r of those across. -/
def across (K : Coding) (f : ℕ → ℤ) (r : ℕ) : ℤ := if r = 0 then f (K.parts.length + 0) else f (K.parts.length + r) - 5 * f (K.parts.length + 0)
/-- The line at l of a matrix. -/
def lineAt (S : Settings) (w : Tensors) (i : ℕ) (key : String) (l k : List ℕ) : ℤ := if i = 0 then w 0 key [l.getD 0 0, S.code.columns * k.getD 0 0 + k.getD 1 0] else w i key (l ++ k)

theorem fine_strays : ∀ n : ℕ, n < 2048 → |1024 * (codeFine.feature n 0 + codeFine.feature n 1) - 224 * (n - 1024)| ≤ 896 ∧ let u := (112 * (n - 1024) - 1024 * codeFinest.feature n 2) / 3
    |1024 * codeFinest.feature n 0 - 96 * (n - 1024) - 2 * u + 5 * u| ≤ 512 ∧ |u| ≤ 1184 := by decide +kernel
theorem column_strays [Dims] (some : K.bars ≠ []) {n : ℕ → ℤ} (h : ∀ c < Dims.width, 0 ≤ n c ∧ n c < 2 ^ K.bits) {c} (hc : c < K.columns) : ∃ m : ℕ → ℤ, (∀ r < K.bars.length, |m r| ≤ (K.strays.getD r 0).1) ∧ ∀ j < K.features,
    64 * 2 ^ (K.bits - 1) * K.feature n j c = 64 * ∑ p ∈ range K.parts.length, (n (K.columns * p + c) - 2 ^ (K.bits - 1)) * (K.gauge.getD p []).getD j 0 + ∑ r ∈ range K.bars.length, m r * across K (fun a => (K.gauge.getD a []).getD j 0) r := by
  cases K
  · have r : 0 ≤ n c ∧ n c < 1024 := h c hc
    have g := two_gauges (n c).toNat (by omega)
    rw [Int.toNat_of_nonneg r.1] at g
    refine ⟨fun _ => 512 * Coding.two.of 0 (n c) 0 - 97 * (n c - 512), fun r (m : r < 1) => by interval_cases r; exact g.2, fun j (m : j < 2) => ?_⟩
    rw [show Coding.two.feature n j c = Coding.two.of 0 (n c) j by simp [Coding.feature, Coding.of, Coding.parts]]
    interval_cases j <;> simp [across, Coding.bars, Coding.parts, Coding.bits, Coding.gauge] <;> linarith [g.1]
  · replace hc : c < Dims.width / 2 := hc
    have r : 0 ≤ n c ∧ n c < 512 := h c (by omega); have r' : 0 ≤ n (Dims.width / 2 + c) ∧ n (Dims.width / 2 + c) < 512 := h (Dims.width / 2 + c) (by omega)
    have g := (three_gauges (n c).toNat (by omega)).1; have g' := (three_gauges (n (Dims.width / 2 + c)).toNat (by omega)).2
    rw [Int.toNat_of_nonneg r.1] at g; rw [Int.toNat_of_nonneg r'.1] at g'
    generalize hu : _ - (256 * 88 : ℤ) = u at g; generalize hv : _ + 88 * n _ = v at g'
    refine ⟨fun _ => u + v, fun r (m : r < 1) => by interval_cases r; exact abs_le.2 (by simp [Coding.strays]; omega), fun j (m : j < 3) => ?_⟩
    rw [show Coding.three.feature n j c = Coding.three.of 0 (n c) j + Coding.three.of 1 (n (Dims.width / 2 + c)) j by simp [Coding.feature, Coding.of, Coding.parts, Coding.columns, sum_range_succ]]
    interval_cases j <;> simp [across, Coding.bars, Coding.parts, Coding.columns, Coding.bits, Coding.gauge, sum_range_succ] <;> omega
  · have r : 0 ≤ n c ∧ n c < 2048 := h c hc
    have g := (fine_gauges.2 (n c).toNat (by omega)).1; have b := (fine_strays (n c).toNat (by omega)).1
    rw [Int.toNat_of_nonneg r.1] at g b
    exact ⟨fun _ => _, fun r (m : r < 1) => by interval_cases r; exact b, fun j m => by simpa [Coding.feature, Coding.parts, Coding.bits, Coding.bars, Coding.gauge, across, codeFine, sum_range_succ, mul_assoc] using g j m⟩
  · have r : 0 ≤ n c ∧ n c < 2048 := h c hc
    have g := (finest_gauges.2 (n c).toNat (by omega)).1; have b := (fine_strays (n c).toNat (by omega)).2
    rw [Int.toNat_of_nonneg r.1] at g b
    exact ⟨fun r => if r = 0 then _ else _, fun r (m : r < 2) => by interval_cases r; exacts [b.1, b.2],
      fun j m => by have := g j m; simp [Coding.feature, Coding.parts, Coding.bits, Coding.bars, Coding.gauge, across, codeFinest, sum_range_succ] at this ⊢; linarith⟩
  · exact (some rfl).elim
theorem straight_of [Dims] {times : ℕ} {w : List ℕ → ℤ} (h : ∀ r < K.bars.length, ∑ c ∈ range K.columns, across K (gauged K.gauge w · c) r ^ 2 ≤ (4096 * K.columns * (K.bars.getD r 0 * times ^ 2) : ℕ)) : Straight K times w := fun some n hn => by
  choose! m b e using fun c => column_strays some hn (c := c)
  have split : 64 * (2 ^ (K.bits - 1) * line K n w - along K n w) = ∑ r ∈ range K.bars.length, ∑ c ∈ range K.columns, m c r * across K (gauged K.gauge w · c) r := by
    rw [line, along, sum_comm, sum_comm (t := range K.columns), mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have a (r) : across K (gauged K.gauge w · c) r = ∑ j ∈ range K.features, across K (fun a => (K.gauge.getD a []).getD j 0) r * w [j, c] := by
      unfold across; split_ifs <;> simp only [gauged, K.sizes.1, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc]
    simp only [a]; simp only [gauged, K.sizes.1, mul_sum, mul_sub (64 : ℤ) (∑ _ ∈ _, _), ← mul_assoc]
    rw [sum_comm (s := range K.parts.length), sum_comm (s := range K.bars.length), ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [e c (mem_range.1 hc) j (mem_range.1 hj), add_mul, mul_sum, sum_mul, sum_mul, add_sub_right_comm, add_eq_right, sub_eq_zero]; exact sum_congr rfl fun _ _ => by ring
  have one (r) (hr : r < K.bars.length) : |∑ c ∈ range K.columns, m c r * across K (gauged K.gauge w · c) r| ≤ 64 * (K.columns * (times * ((K.strays.getD r 0).1 * (K.strays.getD r 0).2))) := by
    have s : 0 ≤ (K.strays.getD r 0).1 ∧ 0 ≤ (K.strays.getD r 0).2 ∧ (K.bars.getD r 0 : ℤ) ≤ (K.strays.getD r 0).2 ^ 2 := by revert r; cases K <;> decide
    have u : ∑ c ∈ range K.columns, m c r ^ 2 ≤ K.columns * (K.strays.getD r 0).1 ^ 2 :=
      (sum_le_card_nsmul _ _ _ fun c hc => sq_le_sq.2 ((b c (mem_range.1 hc) r hr).trans (le_abs_self _))).trans_eq (by simp)
    have v := (h r hr).trans (show _ ≤ 4096 * (K.columns : ℤ) * ((K.strays.getD r 0).2 ^ 2 * times ^ 2) by push_cast; gcongr; exact s.2.2)
    have := s.1; have := s.2.1
    exact abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul u v (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))) (by positivity)
  refine le_of_mul_le_mul_left (a := 64) ?_ (by omega)
  rw [← abs_of_pos (show (0 : ℤ) < 64 by omega), ← abs_mul, split, abs_of_pos (show (0 : ℤ) < 64 by omega)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r m => one r (mem_range.1 m)).trans_eq ?_)
  simp only [← mul_sum]; cases K <;> rfl

/-! ## The rooms -/
theorem gauge_stored [Dims] {key lines cap} (good : (lines.map (·.name)).Nodup ∧ ∀ v ∈ lines, v.name ≠ 26 ∧ v.name ≠ 6 ∧ v.name ≠ 34) (small : ∀ n l, 2 * |W n l| < prime)
    (h : ∀ e, Ok e → ∀ a ∈ (Cap.rules i ⟨key, lines, K.gauge, K.column, cap⟩).zero.head?, prime ∣ a.val W e) (hw : Cap.Bytes ⟨key, lines, K.gauge, K.column, 0⟩ (W.weights i)) {l} (hl : List.Forall₂ (· ≤ ·) l (tops lines)) {a c} (m : a < K.features) (m' : c < K.columns) :
    W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged K.gauge (fun k => W.weights i key (l ++ k)) a c ∧ |gauged K.gauge (fun k => W.weights i key (l ++ k)) a c| ≤ 960 * 128 := by
  have ok := cap_ok (K := K) (key := key) (cap := 0) good (by norm_num)
  obtain ⟨e, he, rfl⟩ := exists_env (.of_map _ good.1) hl
  have b := (Cap.parts ok hw he).2.1 a (K.sizes.1 ▸ m) c (by simp; omega)
  have he := (he.update (v := gaugeAxis K.gauge.length) (i := a) (by simp [K.sizes.1]; omega)).update (v := K.column) (i := c) (by simp; omega)
  have z := h _ he _ rfl
  rw [Ex.val_sub, (Cap.parts ok hw he).1] at z
  values [Nemotron.update_other (u := gaugeAxis _) (v := K.column) (by simp), map_update (v := K.column) fun v m => (good.2 v m).2.1, map_update (v := gaugeAxis _) fun v m => (good.2 v m).2.2] at z
  exact ⟨eq_of_small z (small ..) (b.trans (by norm_num)), b⟩
theorem codeOf_gauge (K : Coding) : codeOf K.gauge = K := by cases K <;> rfl
theorem caps_are : ∀ q ∈ caps S i, ∃ K : Coding, (q.gauge = K.gauge ∧ q.channel = K.column) ∧ ((q.lines.map (·.name)).Nodup ∧ ∀ v ∈ q.lines, v.name ≠ 26 ∧ v.name ≠ 6 ∧ v.name ≠ 34) ∧ q.among (ranges S i) := by
  have z := S.code.axes.2.2.2.2.2.2.2.2; have z' := (S.block i).code.axes.2.2.2.2.2.2.2.2
  simp only [caps, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, List.forall_mem_flatMap, Half.caps]
  refine ⟨⟨⟨_, ⟨rfl, rfl⟩, by simp, decide_eq_true ⟨_, .head _, rfl, by simp [ranged, tops, z], by simp [ranged]⟩⟩, ⟨_, ⟨rfl, rfl⟩, by simp, decide_eq_true ⟨_, .tail _ (.head _), rfl, by simp [ranged, tops, z], by simp [ranged]⟩⟩, fun x m => ?_⟩, fun q m x k => ?_⟩
  · obtain ⟨f, m⟩ := List.mem_ite_nil_right.1 m; obtain rfl := List.mem_singleton.1 m
    exact ⟨_, ⟨rfl, rfl⟩, by simp, decide_eq_true ⟨_, .tail _ (.tail _ (.head _)), by simp [f, ranged], by simp [f, ranged, tops, z], by simp [f, ranged]⟩⟩
  obtain ⟨n, k⟩ := List.mem_ite_nil_left.1 k; obtain ⟨key, j, rfl⟩ := List.mem_map.1 k
  exact ⟨_, ⟨rfl, rfl⟩, by rcases halves_is m with h | h <;> simp [h], decide_eq_true ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, .tail _ (List.mem_map.2 ⟨key, j, rfl⟩)⟩), rfl, by simp [n, ranged, tops, z'], by simp [ranged]⟩⟩
theorem stored (ok : S.ok) (hW : Based D W) (H : (Rules.all (bounding S)).Hold W) (hi : i ≤ S.layers.size) : ∀ x ∈ coded S i, (x.2.1.Nodup ∧ ∀ v ∈ x.2.1, v.name ≠ 26 ∧ v.name ≠ 6) ∧ ∀ l, List.Forall₂ (· ≤ ·) l (tops x.2.1) →
    ∀ a < x.2.2.1.features, ∀ c < x.2.2.1.columns, let g := gauged x.2.2.1.gauge (lineAt S W.weights i x.1 l) a c; W ⟨.cell, i, x.1 ++ "/ints_gauge"⟩ (l ++ [a, c]) = g ∧ |g| ≤ 960 * 128 := by
  obtain _ | i := i
  · refine List.forall_mem_singleton.2 ⟨by simp, fun l hl a ha c hc => ?_⟩
    replace H := H.of_all (.head _); have z := S.code.axes; have z' := S.code.sizes
    let V := update W ⟨.weight, 0, "head/lines"⟩ fun l => W.weights 0 "head/lines" [l.getD 0 0, S.code.columns * l.getD 1 0 + l.getD 2 0]
    have := gauge_stored (W := V) (i := 0) (K := S.code) (key := "head/lines") (lines := [word]) (cap := 0) (by simp) (fun n l => by by_cases q : n = ⟨.weight, 0, "head/lines"⟩ <;> simp [V, q, World.weights, hW.small]) (fun e he x m => by
      obtain rfl := Option.some.inj m; simp only [z'.1]
      have a : e (gaugeAxis S.code.features) < S.code.features := by have := he (gaugeAxis S.code.features); simp at this; omega
      convert (H.of_all (.head _) e he).zero _ (.head _) using 1
      simp +contextual [V, World.weights, a, -Coding.axis_top, -Coding.column_top, z.1, z.2.1]) (fun l hl j _ c _ => by
      obtain ⟨e, he, rfl⟩ := exists_env (by simp) hl
      have := (H.of_all (.head _) _ ((he.update (v := S.code.axis) (i := j) (by simp only at *; omega)).update ‹_›)).within _ (.head _)
      simp [V, World.weights, -Coding.column_top, z.2.1, abs_le] at this ⊢; omega) hl ha hc
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hl.length_eq
    simpa [V, World.weights, lineAt, gauged] using this
  have k := S.block_ok ok hi; have A := (H.of_all (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))).of_all (.head _)
  refine List.forall_mem_map.2 fun q m => ?_
  obtain ⟨K, ⟨g, c⟩, good, among⟩ := caps_are q m; have R := A.of_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))); have B := Cap.bytes among (ranges_hold k hW A)
  obtain ⟨key, lines, _, _, cap⟩ := q; subst g c; rw [codeOf_gauge]
  exact ⟨⟨.of_map _ good.1, fun v m => ⟨(good.2 v m).1, (good.2 v m).2.1⟩⟩, fun l hl a ha c hc => gauge_stored good hW.small (fun e he x m => by obtain rfl := Option.some.inj m; exact (R.of_all (.head _) e he).zero _ (.head _)) B hl ha hc⟩
/-- What a room holds. -/
theorem stray_val (ok : S.ok) (hW : Based D W) (H : (Rules.all (bounding S)).Hold W) (hi : i ≤ S.layers.size) {x} (m : x ∈ coded S i) {r} (hr : r < x.2.2.1.bars.length) (len : r < (strayRooms i x.1 x.2.1 x.2.2.1 x.2.2.2).length) : let q := (strayRooms i x.1 x.2.1 x.2.2.1 x.2.2.2)[r]
    let most := 4096 * x.2.2.1.columns * (x.2.2.1.bars.getD r 0 * x.2.2.2); q.axes = x.2.1 ∧ q.limbs = (most.size + 6) / 7 ∧ ∀ e, Ok e →
      let y := ∑ c ∈ range x.2.2.1.columns, across x.2.2.1 (gauged x.2.2.1.gauge (lineAt S W.weights i x.1 (x.2.1.map e)) · c) r ^ 2; q.a.val W e = most - y ∧ y ≤ 2 ^ 60 := by
  obtain ⟨good, st⟩ := stored ok hW H hi x m; obtain ⟨key, lines, K, times⟩ := x; dsimp only at *
  have row : K.parts.length + r < K.features := by clear len; revert r; cases K <;> decide
  refine ⟨by simp [strayRooms], by simp [strayRooms, hr], fun e he => ?_⟩
  have g (a) (u : a ≤ r) (c) (k : c ∈ range K.columns) := st _ (Ok.tops he _) (K.parts.length + a) (by omega) c (mem_range.1 k); have z := K.axes; have z' := K.sizes
  refine ⟨?_, (sum_le_card_nsmul _ _ ((6 * (960 * 128)) ^ 2) fun c k => sq_le_sq.2 (le_trans ?_ (le_abs_self _))).trans (by have := Dims.sizes.1; simp; omega)⟩; swap
  · have := (g 0 r.zero_le c k).2; have := (g r le_rfl c k).2; unfold across; beta_reduce; rw [abs_le] at *; split_ifs <;> omega
  simp only [strayRooms, List.getElem_mapIdx, List.getD_eq_getElem _ _ hr, across]
  split_ifs <;> values [Ex.val_sum, map_update (v := K.column) fun v m => (good.2 v m).2, z.2.1, sq] <;> refine congrArg _ (sum_congr rfl fun c k => ?_)
  · rw [← (g 0 r.zero_le c k).1]
  · rw [← (g r le_rfl c k).1, ← (g 0 r.zero_le c k).1]
/-- **Each line on features is straight.** -/
theorem straight (ok : S.ok) {w} (F : (body S).Format w) (hi : i ≤ S.layers.size) : ∀ x ∈ coded S i, ∀ l, List.Forall₂ (· ≤ ·) l (tops x.2.1) → Straight x.2.2.1 (if i = 0 then 2 else 1 : ℕ) (lineAt S w i x.1 l) := fun x m l hl => by
  obtain ⟨W, hW, rfl, H⟩ := F
  have B : (Rules.all (bounding S)).Hold W := (once_iff.1 H).1
  obtain ⟨e, he, rfl⟩ := exists_env (stored ok hW B hi x m).1.1 hl
  have t : x.2.2.2 = (if i = 0 then 2 else 1) ^ 2 := by unfold coded at m; split_ifs at m ⊢; exacts [by rw [List.mem_singleton.1 m]; rfl, by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl]
  refine straight_of fun r hr => ?_
  have len : r < (strayRooms i x.1 x.2.1 x.2.2.1 x.2.2.2).length := by simpa [strayRooms] using hr
  obtain ⟨a, n, v⟩ := stray_val ok hW B hi m hr len; have k := List.getElem_mem len; generalize (strayRooms ..)[r] = q at *
  have few : 4096 * x.2.2.1.columns * (x.2.2.1.bars.getD r 0 * x.2.2.2) < 2 ^ 40 := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (x.2.2.1.axes.2.2.2.2.2.1.trans Dims.sizes.1.2.1))).trans_lt (by
    rw [t]; clear n v len; revert r; split_ifs <;> cases x.2.2.1 <;> decide)
  have R : (q.rules i).Hold W := (once_iff.1 H).2 i (by omega) q (List.mem_flatMap.2 ⟨x, m, k⟩)
  have := room_nonneg R (fun u j => ((stored ok hW B hi x m).1.2 u (a ▸ j)).1) (by have := Nat.size_le.2 few; omega) he
  have p : (0 : ℤ) ≤ _ := sum_nonneg fun c (_ : c ∈ range x.2.2.1.columns) => sq_nonneg (across x.2.2.1 (gauged x.2.2.1.gauge (lineAt S W.weights i x.1 (x.2.1.map e)) · c) r)
  rw [(v e he).1] at this; rw [← t]; have := (v e he).2; rw [abs_le] at *; omega
end KL.Ten
