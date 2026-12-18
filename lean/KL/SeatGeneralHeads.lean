-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatGeneralHeads.lean: norms and attention of int_general are those of the family wide. -/
import KL.ReadGeneral
import KL.SeatBits
import KL.MenuTurnsNear
namespace KL.Eval.General
open Finset KL.Broad
open Ints (Layer word sixteenths power codeFinest)
open Spec (Reach)
theorem exp_eq : exp = power := funext fun x => by rw [exp, curve_eq, curve_eq]; rfl
theorem sigmoid_eq : sigmoid = Ints.sigmoid.value Ints.share := funext fun _ => curve_eq ..
theorem norm_eq {w : Layer} {name b length d} {V P : Vec ℤ} (N : Ints.Norm) (h : N.name = name ∧ N.target = length * 2 ^ N.shift ∧ N.width = d ∧ N.floored) : let X := (normOf w name b).apply length N.shift N.top d V P
    X.code.get = N.code w V ∧ (b = false → X.capped = false) ∧ (b → X.carry = (N.row w V).carry ∧ (0 ≤ word w "words/gain" ∧ Ints.round (word w "words/gain" * N.length w V) 32 < 2 ^ N.spill → X.capped = decide ((N.row w V).capped ≠ 0))) := by
  obtain ⟨rfl, t, rfl, f⟩ := h
  have L : max (Int.sqrt (dot N.width V V + word w ("words/" ++ N.name ++ "_eps")) + 1) (word w ("words/" ++ N.name ++ "_floor")) = N.length w V := by rw [Ints.Norm.length, if_pos f]; rfl
  refine ⟨funext fun c => by simp only [RMSNorm.apply, normOf, vec_get, L, clamp_eq, ← t]; rfl, by rintro rfl; rfl, ?_⟩
  rintro rfl; simp only [RMSNorm.apply, normOf, L, if_true, Option.elim, round_eq _ 31]; refine ⟨rfl, fun ⟨_, k⟩ => decide_eq_decide.2 ?_⟩
  simp only [Ints.Norm.row]; generalize Ints.round .. = x at *
  rcases le_or_gt (2 ^ 24) x with u | u; swap; · rw [min_eq_left (show x ≤ 2 ^ 24 - 1 by omega), sub_self]; simp [Spec.bit]; omega
  refine iff_of_true u fun z => ?_
  have s := Spec.spell_bit (x - min x (2 ^ 24 - 1)) N.spill
  rw [Int.emod_eq_of_lt (by omega) (by omega), Spec.spell, sum_eq_zero fun i m => by rw [zero_add, (sum_eq_zero_iff_of_nonneg (f := Spec.bit _) fun _ _ => Int.emod_nonneg _ two_ne_zero).1 z i m, mul_zero]] at s; omega
/-- Keys outside the window weigh nothing. -/
theorem mix_eq [Reach] {scale t n} {s s' : ℕ → ℤ} {v : ℕ → ℕ → ℤ} (some : 0 < n) (h : ∀ r ≤ t, if n ≤ t - r then power (Ints.largest s t - s r) = 0 else s r = s' r) (e) :
    mix scale (40 + Reach.more) (t - (n - 1)) t s' v e = Ints.attend scale s (v · e) t := by
  obtain ⟨o, e1⟩ : ∃ o, o = t - (n - 1) := ⟨_, rfl⟩; obtain ⟨k, e2⟩ : ∃ k, k = t - o := ⟨_, rfl⟩
  have near (j) (hj : j ≤ k) : s' (o + j) = s (o + j) := ((if_neg (by omega)).mp (h (o + j) (by omega))).symm
  have most : largest (fun j => s' (o + j)) k = Ints.largest s t := by
    obtain ⟨a, b, _⟩ := Ints.first_is s t; obtain ⟨c, d, _⟩ := Ints.first_is (fun j => s' (o + j)) k
    rw [largest_eq]; refine le_antisymm ((near _ c).trans_le (b _ (by omega))) ?_
    have within : o ≤ Ints.first s t := by_contra fun y => absurd ((if_pos (by omega)).mp (h _ a)) (by rw [Ints.largest, sub_self]; decide +kernel)
    have := d (Ints.first s t - o) (by omega); rwa [near _ (by omega), Nat.add_sub_cancel' within] at this
  have sum (x : ℕ → ℤ) : ∑ j ∈ range (k + 1), power (Ints.largest s t - s' (o + j)) * x (o + j) = ∑ r ∈ range (t + 1), power (Ints.largest s t - s r) * x r := by
    rw [show t + 1 = o + (k + 1) by omega, sum_range_add _ o, sum_eq_zero (s := range o) fun r m => by have := mem_range.1 m; rw [(if_pos (by omega)).mp (h r (by omega)), zero_mul], zero_add]
    exact sum_congr rfl fun j m => by rw [near j (Nat.le_of_lt_succ (mem_range.1 m))]
  have one := sum 1; simp only [Pi.one_apply, mul_one] at one
  simp only [mix, weightedMean, ← e1, ← e2, vec_get, most, exp_eq, total, dot, one, sum (v · e), show 40 + Reach.more = 39 + Reach.more + 1 by omega, round_eq]
  rw [show 39 + Reach.more + 1 = 40 + Reach.more by omega]; rfl
variable [Z : Shape] {m w : Layer} {E : Ends}
/-- The ends have the layer's width and constant channels. -/
def Wide (E : Ends) (m : Layer) : Prop := E.d_model = Z.c + 1 ∧ ∀ c < Z.c + 1, E.constant c ↔ m "live/last" [c] = 1
theorem Wide.line (h : Wide E m) (code : Ints.Code) (n x) : dot (code.length * (Z.c + 1)) (E.bytes code n) (bytesAt code.length x) = Sized.line code (input m n) x := by
  rw [Ends.bytes, h.1]; refine (dot_bytes code _ _ fun j c => x [j, c]).trans (sum_congr rfl fun j _ => sum_congr rfl fun c k => ?_)
  rw [input, if_congr (h.2 c (mem_range.1 k)) rfl rfl]; rfl
theorem halves (f : ℕ → ℕ → ℤ) : ∑ e ∈ range 128, f (e / 64) (e % 64) = ∑ p ∈ range 2, ∑ c ∈ range 64, f p c := split 2 64 f
theorem all_heads (f : ℕ → ℕ → ℕ → ℕ → ℤ) : ∑ g ∈ range heads, ∑ e ∈ range 128, f (g / 2) (g % 2) (e / 64) (e % 64) = overHeads f := by
  rw [sum_congr rfl fun g _ => halves (f (g / 2) (g % 2))]; exact split _ 2 fun h y => ∑ p ∈ range 2, ∑ c ∈ range 64, f h y p c
variable {X : ℕ → Ints.Row} {t : ℕ} [Reach]
theorem factors_eq {key} (k : key ∈ normedKinds) (F : Facts m w) {S : Mat ℤ} (hS : ∀ h e, S h e = Broad.sums m w X key t (spot h e)) (h) : (headScale w key).factors heads S h = factor w key (squares m w X key t (h / 2) (h % 2)) := by
  unfold headScale factor; rcases F.normed key k with z | ⟨z, p⟩ <;> rw [z]
  · rw [if_neg zero_ne_one, zero_mul, zero_add]; rfl
  rw [if_pos rfl, p, one_mul, add_zero, ratio, squares, ← all_heads]
  simp only [HeadScale.factors, vec_get, normFactor, dot, total, hS, byHead, firstOf, spot, mul_sum, mul_assoc]
theorem turned_eq {key} (k : key ∈ normedKinds) (F : Facts m w) {S : Mat ℤ} (hS : ∀ h e, S h e = Broad.sums m w X key t (spot h e)) {angle : ℕ → ℕ → ℤ × ℤ}
    (a : ∀ y < 2, ∀ c < 64, angle y c = (turn m w "words/cos" t y c + word w "words/still", turn m w "words/sin" t y c)) (h) {e} (he : e < 128) :
    rotated heads (headScale w key) (byHead 64 (w ("words/" ++ key) [·, ·, ·])) angle S h e = Broad.turned m w X key t (h / 2) (h % 2) (e / 64) (e % 64) := by
  simp only [rotated, mat, vec_get, a _ (Nat.mod_lt h two_pos) _ (Nat.mod_lt e (by omega : 0 < 64)), factors_eq k F hS, hS, round_eq _ 30, Broad.turned, Broad.rotated, byHead, spot]
  by_cases c : e < 64
  · rw [if_pos c, if_pos (Nat.div_eq_of_lt c), show (e + 64) / 64 = 1 by omega, Nat.add_mod_right]
  · rw [if_neg c, if_neg (by omega), show (e - 64) / 64 = 0 by omega, show (e - 64) % 64 = e % 64 by omega]
theorem out_eq {key stats parallel} {x : Vec ℤ} {y : ℕ → ℤ} (k : key ∈ normedKinds) (F : Facts m w) (h : ∀ c, dot x.size x (stats c) = y c) : let r := (outScale w key stats parallel).apply (Z.c + 1) x
    r.1 = factor w key (squared y) ∧ r.2.get = fun c => Broad.lit w key * (parallel.getD 0 * y c) := by
  unfold outScale factor; rcases F.normed key k with z | ⟨z, p⟩ <;> rw [z]
  · rw [if_neg zero_ne_one]; simp [OutScale.apply]
  rw [if_pos rfl, p]; simp only [OutScale.apply, vec_get, h, one_mul, add_zero]; exact ⟨rfl, trivial⟩
/-- The tables of positions are those of the recurrence, and far is a window. -/
def Placed (m w : Layer) : Prop := (∀ a < 2, ∀ y < 2, ∀ c < 64, ∀ t < 32 * Reach.spans, ∀ n, (rope m a).table n y c t = (m "words/cos" [t, a, y, c], m "words/sin" [t, a, y, c])) ∧
  ∃ n, 0 < n ∧ ∀ d < Reach.spans, ∀ e < 64, w "words/far" [d, e] = if 32 + n ≤ 32 * d + e then Menu.beyond else 0
omit Z in
theorem reach_eq {n} (h : ∀ d < Reach.spans, ∀ e < 64, w "words/far" [d, e] = if 32 + n ≤ 32 * d + e then Menu.beyond else 0) : reach w = min n (32 * Reach.spans) := by
  rw [reach, ← card_range (min _ _)]; refine congrArg card (ext fun d => ?_)
  simp only [mem_filter, mem_range, lt_min_iff, and_comm]; refine and_congr_left fun k => ?_
  rw [h _ (by omega) _ (by omega)]; split; exacts [iff_of_false (by decide) (by omega), iff_of_true rfl (by omega)]
theorem angle_eq (F : Facts m w) (P : Placed m w) (ht : t < 32 * Reach.spans) (n) {y c} (hy : y < 2) (hc : c < 64) :
    ((attentionOf m w).pos.map (·.table n)).elim (1, 0) (· y c t) = (turn m w "words/cos" t y c + word w "words/still", turn m w "words/sin" t y c) := by
  have b (a) (ha : a < 2) : 0 ≤ w "words/pick" [a] ∧ w "words/pick" [a] ≤ 1 := by have := F.ranges (words "pick" [Broad.angles] 1) (by simp [ranges]) [a] (by simp [words]; omega); simpa [words] using this
  have := b 0 two_pos; have := b 1 one_lt_two; have := (F.words ("still", 1) (by simp [singles])).1; have p := F.pick
  simp only [String.reduceAppend] at this
  simp only [attentionOf, turn, sum_range_succ, range_zero, sum_empty, zero_add]
  split_ifs with u v
  · simp [P.1 0 two_pos y hy c hc t ht, u, show w "words/pick" [1] = 0 by omega, show word w "words/still" = 0 by omega]
  · simp [P.1 1 one_lt_two y hy c hc t ht, v, show w "words/pick" [0] = 0 by omega, show word w "words/still" = 0 by omega]
  · simp [show w "words/pick" [0] = 0 by omega, show w "words/pick" [1] = 0 by omega, show word w "words/still" = 1 by omega]
theorem attention_eq (aim : Z.aim = .whole) (S : Sound m w) (P : Placed m w) (W : Wide E m) (ht : t < 32 * Reach.spans) {x : Vec Row} (G : ∀ r ≤ t, Good m (X r))
    (h : ∀ r ≤ t, (x r).code.get = (X r).code ∧ (x r).carry = (X r).carry) : let y := (attentionOf m w).apply E x t
    y.residual.get = middle m w X t ∧ y.parallel.get = (fun c => Broad.lit w "o" * (word w "words/aside" * output m w X "second_o" t c)) ∧ y.code.get = inner.code w (middle m w X t) ∧ y.capped = false := by
  have F := S.facts; obtain ⟨n, some, far⟩ := P.2
  let sum (key : String) (r : ℕ) : Mat ℤ := let S := mat heads 128 fun h e => dot (3 * E.d_model) (E.bytes codeFinest ((x r).code · / 8)) (coded3 w key h e)
    if key = "q" then S else if r = 0 then firstOf w ("first_" ++ key) else S
  have sum_eq (key r) (hr : r ≤ t) (h' e) : sum key r h' e = Broad.sums m w X key r (spot h' e) := by
    have := W.line codeFinest ((x r).code · / 8) fun k => w key (spot h' e ++ k); rw [(h r hr).1] at this
    unfold Broad.sums; by_cases a : key = "q" <;> by_cases b : r = 0 <;> simp only [sum, a, b, if_true, if_false, ne_eq, not_true, not_false_eq_true, and_self, and_true, and_false, false_and] <;>
      first | rfl | (rw [← a, W.1, (h _ (by omega)).1]; first | exact this | exact b ▸ this) | (rw [W.1, (h _ hr).1]; exact this)
  let angle (r y k : ℕ) := ((attentionOf m w).pos.map (·.table x.size)).elim (1, 0) (· y k r)
  let tn (key : String) (r : ℕ) := rotated heads (headScale w key) (byHead 64 (w ("words/" ++ key) [·, ·, ·])) (angle r) (sum key r)
  have score (g r) (hr : r ≤ t) : (total 2 fun z => (attentionOf m w).pair_mixing g z * dot 128 (tn "q" t (g - g % 2 + z)) (tn "k" r (g - g % 2 + z))) = cross m w X t X r (g / 2) (g % 2) 0 := by
    rw [cross, sub_zero]; refine sum_congr rfl fun z k => congrArg _ ?_; have := mem_range.1 k
    rw [← halves]; refine sum_congr rfl fun e k => ?_
    rw [turned_eq (by simp) F (sum_eq _ _ le_rfl) (fun _ a _ b => angle_eq F P ht _ a b) _ (mem_range.1 k), turned_eq (by simp) F (sum_eq _ _ hr) (fun _ a _ b => angle_eq F P (by omega) _ a b) _ (mem_range.1 k),
      show (g - g % 2 + z) / 2 = g / 2 by omega, show (g - g % 2 + z) % 2 = z by omega]
  let o := vec (heads * 128) fun i => mix (w "words/o" [i / 128 / 2, i / 128 % 2]) (40 + Reach.more) ((attentionOf m w).mask.elim 0 fun W => t - (W - 1)) t
    (fun j => total 2 fun z => (attentionOf m w).pair_mixing (i / 128) z * dot 128 (tn "q" t (i / 128 - i / 128 % 2 + z)) (tn "k" j (i / 128 - i / 128 % 2 + z))) (fun j e => clampHigh (round (sum "v" j (i / 128) e) 8 + 2 ^ 14) 9 6 - 2 ^ 14) (i % 128)
  have first : ((attentionOf m w).mask.elim 0 fun W => t - (W - 1)) = t - (n - 1) := by simp only [attentionOf, reach_eq far]; split <;> simp only [Option.elim] <;> omega
  have out (key c) : dot o.size o (outOf w key c) = output m w X key t c := by
    rw [output, ← all_heads, ← split]; refine sum_congr rfl fun i k => congrArg (· * _) ?_; replace k : i / 128 < heads := Nat.div_lt_of_lt_mul (mul_comm heads 128 ▸ mem_range.1 k)
    simp only [o, vec_get, first]
    rw [mix_eq (s := Broad.score m w X t (i / 128 / 2) (i / 128 % 2)) some fun r hr => by rw [score _ r hr]; exact S.sees G ht ⟨by unfold heads at k; omega, Nat.mod_lt _ two_pos, two_pos, by omega⟩ some far r hr]
    unfold Ints.attend; dsimp only; congr 2; refine sum_congr rfl fun r k => ?_
    rw [sum_eq _ r (Nat.le_of_lt_succ (mem_range.1 k)), round_eq _ 7, clamp_eq]; rfl
  obtain ⟨a, b⟩ := out_eq (key := "o") (stats := outOf w "second_o") (parallel := .some (word w "words/aside")) (by simp) F (out "second_o")
  have V : (fun c => (x t).carry * (x t).value c + ((outScale w "o" (outOf w "second_o") (.some (word w "words/aside"))).apply (Z.c + 1) o).1 * dot o.size o (outOf w "o" c)) = middle m w X t :=
    funext fun c => by rw [a, out, Row.value, (h t le_rfl).1, (h t le_rfl).2]; rfl
  have N := norm_eq (w := w) (name := "inner") (b := false) (length := 122880) (V := vec (Z.c + 1) (middle m w X t)) (P := ((outScale w "o" (outOf w "second_o") (.some (word w "words/aside"))).apply (Z.c + 1) o).2) (d := Z.c + 1) Broad.inner (by rw [Broad.inner, aim]; exact ⟨rfl, rfl, rfl, rfl⟩)
  rw [show Broad.inner.shift = 37 by rw [Broad.inner, aim]; rfl, show Broad.inner.top = 5 from rfl, ← V, ← W.1] at N; rw [← W.1] at b; rw [← V, ← W.1]
  exact ⟨rfl, b, N.1, N.2.1 rfl⟩
end KL.Eval.General
