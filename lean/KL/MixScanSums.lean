-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanSums.lean: the values of the scan's public tensors, of sums over keys, and of the marks. -/
import KL.MixScanRules
import KL.MixScanWords
import KL.MambaSums
namespace KL.Bf16.Mix.Scan
open Finset Function Spec Nemotron
open Ints (Here)
open Nemotron.Axis (keyspan)
open KL.Mamba (look look_ok keys_val)
variable {K : Scan} {B : Batch} {S : Starts} {W L : World} {e : Env} {i a s t j k : ℕ}
attribute [-simp] Ends.Model.bits_eq
@[simp] theorem val_is (v k) : (is v k).val L e = if e v = k then 1 else 0 := by simp [is]
/-- The same place, on the row j. -/
def far (B : Batch) (e : Env) (j : ℕ) : Env := update (update (look B e j) B.span (j / 32)) pos (j % 32)
@[simp] theorem far_other {v : Var} (h : 6 ≤ v.name) : far B e j v = e v := by simp [far, show v.name ≠ 2 ∧ v.name ≠ 3 ∧ v.name ≠ 4 ∧ v.name ≠ 5 by omega]
theorem look_update {v : Var} (h : 6 ≤ v.name) : update (look B e j) v k = look B (update e v k) j := by
  rw [look, look, update_comm (by rintro rfl; simp at h), update_comm (a := keyspan B) (by rintro rfl; simp at h)]
theorem sum_keys (hB : B.broad) (y : Dy) : (Dy.sums [keyspan B, Axis.key] y).val L e = ∑ j ∈ range (32 * B.spans), y.val L (look B e j) := by
  simp only [Dy.val, ← sum_div, ← Int.cast_sum, ← keys_val hB]; rfl
structure Public [Reach] (K : Scan) (B : Batch) (S : Starts) (W L : World) : Prop extends Tiled B S W L where
  own : Based (K.data B) W
variable [Reach] (P : Public K B S W L) (H : Here B a s t e) (hj : j < 32 * B.spans)
include H hj in
theorem here_far : Here B a s j (far B e j) ∧ Here B a s t (look B e j) :=
  ⟨⟨((look_ok H.ok hj).update (by simp; omega)).update (by simp; omega), by simp [far, H.card], by simp [far, H.slot], by simp [far, row, Nat.div_add_mod]⟩, look_ok H.ok hj, by simp [H.card], by simp [H.slot], by simp [H.row]⟩
include hj in
theorem at_key (x : Ex) : (atKey B x).val L (look B e j) = x.val L (far B e j) := by
  simp [atKey, far, show j / 32 < B.spans - 1 + 1 by omega, show j % 32 < 32 by omega]
include hj in
theorem of_key (x : Dy) : (ofKey B x).val L (look B e j) = x.val L (far B e j) := congrArg (fun z : ℤ => (z : ℚ) / _) (at_key hj _)
include P
theorem data_val : let n := B.spans - 1; let m := max B.spans 32 - 1; let D (key : String) := L ⟨.data, 0, key⟩
    ((∀ k ≤ 1, ∀ s ≤ n, D "scan/own" [k, s] = if k ≤ s then 1 else 0) ∧ (∀ a ≤ 2 * B.spans - 1, ∀ s ≤ n, D "scan/back" [a, s] = if s = a % B.spans - a / B.spans then 1 else 0) ∧
      (∀ a ≤ 127, ∀ j ≤ 63, D "scan/recent" [a, j] = if j = (a % 32 + a / 32 + 61) % 64 then 1 else 0) ∧ ∀ a ≤ 31, ∀ j ≤ 63, D "scan/last" [a, j] = if j = (a + 63) % 64 then 1 else 0) ∧
    ((∀ a ≤ n, ∀ b ≤ n, D "scan/less_span" [a, b] = if a < b then 1 else 0) ∧ (∀ a ≤ n, ∀ b ≤ n, D "scan/same_span" [a, b] = if a = b then 1 else 0) ∧
      (∀ a ≤ 31, ∀ b ≤ 31, D "scan/less" [a, b] = if a < b then 1 else 0) ∧ ∀ a ≤ 31, ∀ b ≤ 31, D "scan/same" [a, b] = if a = b then 1 else 0) ∧
    ((∀ a ≤ n, ∀ b ≤ m, D "scan/less_high" [a, b] = if a < b then 1 else 0) ∧ (∀ a ≤ n, ∀ b ≤ m, D "scan/same_high" [a, b] = if a = b then 1 else 0) ∧ ∀ a ≤ 31, ∀ b ≤ m, D "scan/less_low" [a, b] = if a < b then 1 else 0) ∧
    (∀ a ≤ m, D "scan/marks" [a] = a) ∧ (∀ a ≤ n, D "scan/spans" [a] = 32 * a) ∧ (∀ a ≤ 31, D "scan/places" [a] = a) ∧ (∀ a ≤ m, D "scan/beyond" [a] = if 31 < a then 1 else 0) ∧
    ∀ a ≤ K.seat.top, D "scan/upper" [a] = if a / K.heads = 1 then 1 else 0 := by
  have h := P.own.data
  simp only [data, List.map, List.forall_mem_cons, fun key => (P.same ⟨.data, 0, key⟩ nofun).symm] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := h
  dsimp only
  constructorm* _ ∧ _ <;> intros
  all_goals first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8] | rw [h9] | rw [h10] | rw [h11] | rw [h12] | rw [h13] | rw [h14] | rw [h15]
  all_goals simp [truth, *, -seat_top]
include H
theorem begins : (if B.packed then starts B else is B.span 0).val L e = if B.start S a s t = 32 * e B.span then 1 else 0 := by
  by_cases p : B.packed
  · rw [if_pos p, P.val _ _ (by simp [starts, Batch.reads]), val_starts P.ok P.laid H.ok p, H.card, H.slot, H.row]
  · simp [p, Batch.start, Batch.first]
theorem opening_val : (opening B).val L e = (if t = B.start S a s t then 1 else 0) ∧ (position B).val L e = t := by
  obtain ⟨-, -, -, -, h, h', -⟩ := data_val P
  have := H.span P.ok; have := H.start P.ok P.laid.admits rfl; have : B.start S a s t ≤ t := start_le
  exact ⟨by rw [opening, Ex.val_mul, begins P H, val_is]; split_ifs <;> omega, by simp [position, known, h (e B.span) (by omega), h' (e pos) (by omega)]; omega⟩
include hj in
theorem lagged_val {key more} {lag : ℕ} (l : lag ≤ 3) (h : ∀ k ≤ 1, (known key [more ++ [pos], [back, Axis.key]]).val L (update (look B e j) back k) = if 32 * k + j % 32 = (e pos + 64 - lag) % 64 then 1 else 0) :
    (lagged B key more).val L (look B e j) = if j = t - lag ∧ lag ≤ t - B.start S a s t then 1 else 0 := by
  obtain ⟨⟨d, d', -⟩, -⟩ := data_val P
  have r := H.span P.ok; have := H.start P.ok P.laid.admits rfl; have : B.start S a s t ≤ t := start_le
  have own (k) (m : k ≤ 1) : (if B.packed then 1 - is back 1 * starts B else known "scan/own" [[back], [B.span]]).val L (update (look B e j) back k) = if k = 1 ∧ B.start S a s t = 32 * e B.span then 0 else 1 := by
    have := begins P ((here_far H hj).2.update back m)
    by_cases p : B.packed <;> simp only [p, if_true, Bool.false_eq_true, if_false] at this ⊢
    · simp [this]; split_ifs <;> omega
    · simp [known, d k m (e B.span) (by omega)] at this ⊢; split_ifs at * <;> omega
  have u := d' (e B.span) (by omega) (j / 32) (by omega); have v := d' (B.spans + e B.span) (by omega) (j / 32) (by omega)
  rw [Nat.add_mod_left, Nat.add_div_left _ (by omega)] at v; rw [Nat.mod_eq_of_lt r.1, Nat.div_eq_of_lt r.1] at u v
  simp only [lagged, Ex.val_sum, back_top, sum_range_succ, range_zero, sum_empty, Ex.val_mul, own 0 zero_le_one, own 1 le_rfl, h 0 zero_le_one, h 1 le_rfl]
  simp [known, show B.spans - 1 + 1 = B.spans by omega, u, v]; split_ifs <;> omega
theorem previous_val (x : Ex) : (previous B x).val L e = if t = B.start S a s t then 0 else x.val L (far B e (t - 1)) := by
  obtain ⟨⟨-, -, -, d⟩, -⟩ := data_val P
  have r := H.span P.ok; have : B.start S a s t ≤ t := start_le
  rw [previous, keys_val P.ok.broad, sum_congr rfl fun j m => by
    rw [Ex.val_mul, at_key (mem_range.1 m), lagged_val P H (mem_range.1 m) (lag := 1) (by omega) fun k l => by simp [known, d (e pos) (by omega) (32 * k + j % 32) (by omega)]]]
  simp [ite_and, show t - 1 < 32 * B.spans by omega]; split_ifs <;> first | rfl | omega
theorem recent_val (x y : Dy) {f g : ℕ → ℚ} (hx : ∀ k < 4, ∀ j < 32 * B.spans, x.val L (look B (update e tap k) j) = f k) (hy : ∀ k < 4, ∀ j ≤ t, B.start S a s t ≤ j → y.val L (far B (update e tap k) j) = g (j - B.start S a s t)) :
    (Dy.sums [tap, keyspan B, Axis.key] (lagged B "scan/recent" [tap] * x * ofKey B y)).val L e = ∑ k ∈ range 4, f k * if 3 ≤ t - B.start S a s t + k then g (t - B.start S a s t + k - 3) else 0 := by
  obtain ⟨⟨-, -, d, -⟩, -⟩ := data_val P
  have r := H.span P.ok; have : B.start S a s t ≤ t := start_le
  refine total_here H tap rfl fun k m G => ?_
  rw [show Dy.val L _ (List.foldr ..) = _ from sum_keys P.ok.broad _, sum_congr rfl fun j n => by
    rw [Dy.val_mul, Dy.val_mul, of_key (mem_range.1 n), hx k m j (mem_range.1 n), Dy.val_whole, lagged_val P G (mem_range.1 n) (lag := 3 - k) (by omega) fun c l => by
      simp [known, d (32 * k + e pos) (by omega) (32 * c + j % 32) (by omega)]; split_ifs <;> omega]]
  simp [ite_and, show t - (3 - k) < 32 * B.spans by omega]; split_ifs; swap; · rfl
  rw [hy k m _ (by omega) (by omega)]; congr 2; omega

/-- The marks of a token and head are the one-hots of these rows' digits. -/
def Marked (B : Batch) (b : ℕ → ℕ → ℕ → ℤ) (M : ℕ → ℕ) : Prop := ∀ k < 3, M k < 32 * max B.spans 32 ∧ ∀ m < max B.spans 32, (b 0 k m = if m = M k / 32 then 1 else 0) ∧ b 1 k m = if m = M k % 32 then 1 else 0
abbrev marksAt (L : World) (i a s t g h p k m : ℕ) : ℤ := L ⟨.cell, i, "scan_marks"⟩ [p, a, s, t, g, h, k, m]
omit P in
theorem sum_marks (x : Ex) (f : ℕ → ℤ) (h : ∀ m < max B.spans 32, x.val L (update e (mark B) m) = f m) : (Ex.sum (mark B) x).val L e = ∑ m ∈ range (max B.spans 32), f m := H.sum _ (by simp) fun m l _ => h m l
omit P in
theorem marks_at (p) : ((K.marks B i).plane p).val L e = marksAt L i a s t (e K.group) (e K.member) p (e edge) (e (mark B)) := by simp [marks, Cell.bits, heads', H.card, H.slot, H.row]
theorem mark_sums : let b := marksAt L i a s t (e K.group) (e K.member); let t := K.marks B i; let n := max B.spans 32
    (∀ c : ℤ, (Ex.sum (mark B) (t.plane 0 + .num c * t.plane 1)).val L e = ∑ m ∈ range n, b 0 (e edge) m + c * ∑ m ∈ range n, b 1 (e edge) m) ∧
    (Ex.sums [edge, mark B] (known "scan/beyond" [[mark B]] * t.plane 1)).val L e = ∑ k ∈ range 3, ∑ m ∈ range n, b 1 k m * if 31 < m then 1 else 0 := by
  obtain ⟨-, -, -, -, -, -, d, -⟩ := data_val P
  refine ⟨fun c => ?_, H.sum edge rfl fun k _ G => sum_marks G _ _ fun m l => ?_⟩
  · rw [mul_sum, ← sum_add_distrib]; exact sum_marks H _ _ fun m l => by simp only [Ex.val_add, Ex.val_mul, marks_at (H.update (mark B) (i := m) (by simp; omega))]; simp
  rw [List.foldr_nil, Ex.val_mul, marks_at (G.update (mark B) (i := m) (by simp; omega)), mul_comm]; simp [known, d m (by omega)]
variable {M : ℕ → ℕ} (h : Marked B (marksAt L i a s t (e K.group) (e K.member)) M)
include h
theorem ages_val : (K.ages B i).val L e = t * (digits (ageBits B) old).val ((K.state B i).bits L e) - (M 0 + (4 ^ ageBits B * M 1 + 4 ^ (ageBits B * 2) * M 2)) := by
  obtain ⟨-, -, -, d, -⟩ := data_val P
  rw [ages, Ex.val_sub, Ex.val_mul, (opening_val P H).2, Ex.sums_cons, H.sum edge rfl (f := fun k => 4 ^ (ageBits B * k) * M k) fun k (l : k < 3) G => ?_]
  · simp [sum_range_succ, add_assoc]
  have := (h k l).1
  refine (sum_marks G _ (fun m => 4 ^ (ageBits B * k) * (32 * (if m = M k / 32 then (m : ℤ) else 0) + if m = M k % 32 then (m : ℤ) else 0)) fun m n => ?_).trans ?_
  · simp only [List.foldr_nil, Ex.val_add, Ex.val_mul, marks_at (G.update (mark B) (i := m) (by simp; omega))]
    simp [byEdge, known, d m (by omega), (h k l).2 m n, l, mul_assoc, mul_add, mul_comm (m : ℤ)]
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq', mem_range]; rw [if_pos (by omega), if_pos (by omega)]; congr 1; omega
include hj
theorem windows_val : (K.windows B i).val L (look B e j) = (if j = t then 1 else 0) + (∑ k ∈ range 3, drop k * ((if j < t then (old k).val ((K.state B i).bits L e) else 0) - if j < M k then 1 else 0) : ℤ) / 2 ^ 16 := by
  obtain ⟨-, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, -⟩ := data_val P
  have r := H.span P.ok
  have v := (here_far H hj).2.sum (W := L) edge (x := byEdge drop * K.ahead B i) rfl (f := fun k => drop k * if j < M k then 1 else 0) fun k (l : k < 3) G => by
    have := (h k l).1
    have u (p name v c) (hc : c < max B.spans 32) (z : ∀ m < max B.spans 32, marksAt L i a s t (e K.group) (e K.member) p k m = if m = c then 1 else 0) (n : v.name < 6) :
        (Ex.sum (mark B) ((K.marks B i).plane p * known name [[v], [mark B]])).val L (update (look B e j) edge k) = L ⟨.data, 0, name⟩ [look B e j v, c] :=
      (sum_marks G _ _ fun m l => by rw [Ex.val_mul, marks_at (G.update (mark B) (i := m) (by simp; omega))]; simp [known, show v.name ≠ 117 ∧ v.name ≠ 116 by omega]).trans (sum_hot hc z (L ⟨.data, 0, name⟩ [look B e j v, ·]))
    simp only [ahead, Ex.val_add, Ex.val_mul, fun name => u 0 name (keyspan B) _ (by omega) ((h k l).2 · · |>.1) (by simp), u 1 _ Axis.key _ (by omega) ((h k l).2 · · |>.2) (by simp)]
    rw [show (byEdge drop).val L _ = drop k by simp [byEdge, l]]; congr 1
    simp [d1 (j / 32) (by omega) (M k / 32) (by omega), d2 (j / 32) (by omega) (M k / 32) (by omega), d3 (j % 32) (by omega) (M k % 32) (by omega)]; split_ifs <;> omega
  have b : (K.state B i).bits L (look B e j) = (K.state B i).bits L e := Spliced.congr (by simp [state, heads'])
  simp only [windows, Dy.val_add, Dy.val_mul, Dy.val_whole, Dy.val_two, Ex.val_sub, Ex.val_mul _ (_ + _), v, ex_val, b]
  rw [show (known "scan/same_span" _ * _).val L _ = if j = t then 1 else 0 by simp [known, c2 (j / 32) (by omega) (e B.span) (by omega), c4 (j % 32) (by omega) (e pos) (by omega)]; split_ifs <;> omega,
    show (known "scan/less_span" _ + _).val L _ = if j < t then 1 else 0 by simp [known, c1 (j / 32) (by omega) (e B.span) (by omega), c2 (j / 32) (by omega) (e B.span) (by omega), c3 (j % 32) (by omega) (e pos) (by omega)]; split_ifs <;> omega]
  by_cases c : j < t <;> simp [c, List.range_succ, sum_range_succ, -mul_ite] <;> ring
end KL.Bf16.Mix.Scan
