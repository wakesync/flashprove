-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysNearEnds.lean: a token that can't be answered lies 32 nats under each that can, in integers if Settings.bars passes. -/
import KL.SaysTen
import KL.SaysFloats
import KL.SaysClaim
import KL.LineupTotal
set_option exponentiation.threshold 300
namespace KL.Says
open Finset FlashProve KL.Ends Spec
open StatementLanguage hiding Model
/-- On texts of so many rows. -/
def Barred (m : Meant) (rows : ℕ) : Prop := (0 < m.vocabulary → m.answerable 0) ∧ ∀ l : List ℕ, l.length ≤ rows → ∀ y < m.vocabulary, ¬m.answerable y → ∀ v, m.answerable v → m.logit l (l.length - 1) y + 2 ^ 15 ≤ m.logit l (l.length - 1) v
/-- So its gap under the plain rule is at least 828, and over the clip of 2,816 up to a temperature of 300 / 256. -/
theorem Barred.gap {m rows Z n r t y} (h : Barred m rows) (ht : t < rows ∧ t < r.text.length) (hy : y < m.vocabulary ∧ ¬m.answerable y) (v : m.vocabulary = Z.vocabulary) : let d := rule Z n
    2 ^ 15 - (25552 * r.temperature / 256 : ℕ) ≤ largest d.vocabulary fun v => logitAt m r t v - logitAt m r t y + ((noise d r t v : ℤ) - noise d r t y + if v < y then 1 else 0) := by
  have a : HashCore.Md.guTop / 2 ^ 33 = 817669 := by decide +kernel
  have := HashCore.Md.TG_le (HashCore.Md.noiseSlot (HashCore.Md.hw r.seed t y))
  have b := Nat.div_le_div_right (c := 256) (Nat.mul_le_mul_right r.temperature (show HashCore.Md.TN 10 (HashCore.Md.noiseSlot (HashCore.Md.hw r.seed t y)) ≤ 25552 by unfold HashCore.Md.TN; omega))
  rw [← noiseAt_slot] at b; change noise (rule Z n) r t y ≤ _ at b
  have c := Int.floor_le_floor (h.2 (r.text.take (t + 1)) (by simp; omega) y hy.1 hy.2 0 (h.1 (by omega)))
  rw [List.length_take_of_le ht.2, Nat.succ_sub_one, show (2 ^ 15 : ℚ) = (2 ^ 15 : ℤ) by norm_num, Int.floor_add_intCast] at c
  exact le_trans (by simp only [logitAt]; omega) (le_largest _ (show 0 < Z.vocabulary by omega))
/-- In races the gap is over the clip, if the token's heat has a member so far ahead. -/
theorem race_gap {K : Manner} {low row T N y v} (h : row y / 2 ^ low + 2 ^ 15 ≤ row v / 2 ^ low) (k : 0 < K.heats ∧ v % K.heats = y % K.heats ∧ v / K.heats < K.members) (n : ∀ x, N x ≤ 31940) : 8 * 828 ≤ K.gap low row T N y := by
  have a : _ ≤ trail K.heats (K.heatRow low row T N) (y % K.heats) := le_largest _ (Nat.mod_lt y k.1)
  have b : _ ≤ trail K.members (K.memberRow low row N (y % K.heats)) (y / K.heats) := le_largest _ k.2.2
  have := n (K.heats + y / K.heats)
  rw [Manner.memberRow, Manner.memberRow, Nat.div_add_mod, show K.heats * (v / K.heats) + y % K.heats = v from k.2.1 ▸ Nat.div_add_mod ..] at b
  rw [Manner.gap]; omega
variable {M : Model} {w : Tensors}
/-- The head's input and lines are short enough, if a token may lack. -/
def Leads (M : Model) (w : Tensors) : Prop := M.used < M.vocabulary ∨ M.framed → M.gauged = false ∧ M.gained = false ∧ ∃ n most : ℕ, (n ^ 2 * M.headCap ≤ most ^ 2 ∧ most + 2 ^ (M.low + 15) ≤ 2 ^ (M.width - 1)) ∧
  ∀ u t, (∀ t c, |u t c| ≤ max (-M.embedding.1) M.embedding.2 ⊔ 0) → t < 1024 → ∑ c ∈ range M.inputs, M.body.out w u t c ^ 2 ≤ (n : ℤ) ^ 2
def Answers (m : Meant) (M : Model) (w : Tensors) : Prop := ∀ v < M.vocabulary, (if m.answerable v then 0 else 4096 : ℤ) = M.barred w v
theorem Answers.iff {m} (h : Answers m M w) (k : ∀ v, m.answerable v → v < M.vocabulary) : (fun y => m.answerable y = true) = fun y => y < M.vocabulary ∧ M.loss w y = 0 := funext fun y => propext <|
  (and_iff_right_of_imp (k y)).symm.trans (and_congr_right fun l => by have := h y l; unfold Model.barred at this; split_ifs at this with a b b <;> first | omega | simp [a, b])
theorem answers {R : Rules} {a N} (v : a.vocabulary = M.vocabulary) (k : a.answerable = (shape M 0 fun _ => []).answerable) (mark : ∀ v, R.marked N v ↔ w 0 "head/unused" [v] = 0) : Answers (R.meaning a N) M w := fun y hy =>
  .trans (if_congr (by simp only [Rules.meaning, NumberFormat.meaning, k, v, shape, Model.loss, Model.lacking]; split_ifs <;> simp_all) rfl rfl) (apply_ite Nat.cast ..).symm
variable {B : Batch} {q : Manner} {three : Bool}
def full : Batch := ⟨1, 1, 32, false⟩
/-- Tokens that aren't used lie 32 nats under the least logit. -/
def _root_.KL.Ten.Settings.bars (S : KL.Ten.Settings) : Bool := S.dims.used < S.dims.tokens → S.logit + 2 ^ (S.unit - 10 + 15) ≤ 2 ^ (S.width - 1)
/-- The ends that these settings give. -/
def Closes (Z : KL.Ten.Settings) (M : Model) : Prop := (M.framed = false ∧ M.gained = false ∧ M.bent = false) ∧ M.used = Z.dims.used ∧ M.vocabulary = Z.dims.tokens ∧ M.low = Z.unit - 10 ∧ M.width = Z.width
theorem barred_ten {R : Rules} {N c f n b C Z} (A : Means (R.meaning (shape M c f n b) N) M w C) (F : M.Format w) (e : M.vocabulary ≤ M.lines) (h : Closes Z M) (ok : Z.ok) (p : Z.passes) (bars : Z.bars)
    (same : Lineup.meant M.body = Lineup.meant (Every.flat Z)) (rows) : Barred (R.meaning (shape M c f n b) N) rows := by
  obtain ⟨⟨g₁, g₂, g₃⟩, u₁, u₂, u₃, u₄⟩ := h; have d := Z.dims.fit.2.2.2
  have ans (v) : (R.meaning (shape M c f n b) N).answerable v ↔ v < M.used := by
    simp only [Rules.meaning, NumberFormat.meaning, shape, g₁, Bool.false_eq_true, if_false]; split_ifs <;> simp <;> omega
  refine ⟨fun _ => (ans 0).2 (by omega), fun l _ y (hy : y < M.vocabulary) no v yes => ?_⟩
  rw [ans] at no yes; rw [A.logit, A.logit]; norm_cast
  have f2 := of_decide_eq_true bars (by omega); rw [← u₃, ← u₄] at f2; zify at f2; rw [pow_add] at f2
  have p1 : |M.rawSum w l v| ≤ Z.logit := by
    have := Every.flat_logit ok p ((congrArg (·.2.2.2.2.1 w) same).mp F.1) (M.embed w l) (l.length - 1) (v := v) (show v < Z.dims.lines by omega)
    rwa [← show M.body.inputs = (Every.flat Z).inputs from congrArg (·.2.1) same, ← show M.body.out = (Every.flat Z).out from congrArg (·.2.2.2.2.2.1) same] at this
  have p2 : M.rawSum w l y = 0 := sum_eq_zero fun k m => by
    have := (single_le_sum (f := fun k => w 0 "head/lines" [y, k] ^ 2) (fun _ _ => sq_nonneg _) m).trans ((F.2 y (by omega)).1.2.2 fun _ => by omega)
    rw [if_neg fun z => no z.1] at this; rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)), mul_zero]
  have l1 : M.loss w v = 0 := by unfold Model.loss Model.lacking; rw [if_pos (by omega), if_neg (by omega)]
  have l2 : M.loss w y = 2 ^ (M.width - 1) := by unfold Model.loss Model.lacking; rw [if_pos (by omega), if_pos (by omega)]
  simp only [Model.logits, Model.headSum, Model.bend, g₃, Model.gain, g₂, l1, l2, p2, Bool.false_eq_true, if_false, one_mul]
  rw [← Int.add_mul_ediv_right _ _ (two_pow_pos M.low).ne']; exact Int.ediv_le_ediv (two_pow_pos _) (by rw [abs_le] at p1; push_cast; omega)
theorem barred_floats {X : Bf16.Whole} (F : X.Format w) (ok : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100) (rows) : Barred (Floats.rules.meaning (Floats.program X w) (Bf16.numbers w)) rows := by
  have ans (v) : (Floats.rules.meaning (Floats.program X w) (Bf16.numbers w)).answerable v ↔ v < X.ends.lines ∧ Bf16.numbers w 0 "head/unused" [v] = 0 := by
    simp [Rules.meaning, NumberFormat.meaning, Floats.program, Floats.shape, Floats.rules]; exact fun _ => .rfl
  refine ⟨fun e => (ans 0).2 ⟨e, F.unused.1⟩, fun l _ y hy no v yes => ?_⟩
  rw [ans] at no yes; rw [(Floats.means F ok).logit, (Floats.means F ok).logit]
  have a := abs_le.1 (F.head ok.1 l hy); have b := abs_le.1 (F.head ok.1 l yes.1)
  simp only [Bf16.Whole.logits, yes.2, ((F.unused.2 y hy).resolve_left fun c => no ⟨hy, c⟩).1]
  generalize Bf16.line _ _ _ [y] = s, Bf16.line _ _ _ [v] = s' at *
  linarith [Int.ceil_lt_add_one (2 ^ 10 * (s - 2 ^ 272 * 1)), Int.le_ceil (2 ^ 10 * (s' - 2 ^ 272 * 0)), a.2, b.1]
end KL.Says
