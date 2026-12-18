-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps over the prime that fingerprint and binary end share. -/
import Direct.FingerprintWeights
import Direct.FingerprintTests
import Direct.Twins.Binary
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {s : State} {x N : SecretV} {Y X : ℕ}

theorem foldrM_back {f : ReductionStep → LeafV → V LeafV} (step : ∀ q w, ∃ v : LeafV, f q w = pure v ∧ ∀ h i, v [h, i] = pull q (w [·, ·]) h i)
    {w : LeafV} {u} (start : ∀ h i, w [h, i] = back [] u h i) : ∀ l : List ReductionStep, ∃ v : LeafV, l.foldrM f w = pure v ∧ ∀ h i, v [h, i] = back l u h i
  | [] => ⟨w, rfl, start⟩
  | q :: l => by
    obtain ⟨v, a, b⟩ := foldrM_back step start l
    obtain ⟨v', a', b'⟩ := step q v
    exact ⟨v', by rw [List.foldrM_cons, a, pure_bind, a'], fun h i => by rw [b', funext₂ b]; rfl⟩
theorem minusReduction_eq (k : CoinV) : minusReduction.V N Y X k = V.claim N (fun n => -∑ j ∈ range 128, k j * reduced Y X (n [·, ·]) j) 1 := by
  delta minusReduction.V; simp only [V.define, pure_bind]
  generalize e : List.foldrM (m := V) _ _ _ = m
  obtain ⟨v, rfl, b⟩ : ∃ v : LeafV, m = pure v ∧ ∀ h i, v [h, i] = back (reduction Y X) (-k ·) h i := by
    subst e
    refine foldrM_back (fun q w => ⟨_, rfl, fun h i => ?_⟩) (fun h i => ?_) _
    · simp only [clip_two, onFirst, onNone, pull, part_sum (w [·, ·])]
    · simp only [clip_two, clip_one, onFirst, onNone, back, List.foldr_nil]
      split_ifs <;> first | rfl | omega
  simp only [pure_bind, b, back_sum, neg_mul, sum_neg_distrib]
theorem reduced_linear (k : ℕ → F) : IsLinearMap F fun n : Values => -∑ j ∈ range 128, k j * reduced Y X (n [·, ·]) j := by
  simp only [← back_sum]; linear_sum

theorem bitsOfE_ext (a : Values) (l) {j} (hj : j < 128) :
    bitsOfE (Bin.ext a l) j = if (a (l ++ [j / 64])).val.testBit (j % 64) then (1 : F) else 0 := by
  have e (n) : (HashCore.Bf.ofNat n).toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'
  rw [bitsOfE, Bin.ext, Bin.of_words fun h => (a (l ++ [h])).val, Ef.co_of _ (by unfold extTop; omega), e, Nat.testBit_mod_two_pow,
    decide_eq_true (Nat.mod_lt j (by decide)), Bool.true_and]
theorem bitsE_eq {w : LeafV} {shape} (h : w.shape = shape ++ [2]) :
    ∃ v : LeafV, bitsE.V w = pure v ∧ ∀ l, List.Forall₂ (· < ·) l shape → ∀ j < 128, v (l ++ [j]) = bitsOfE (Bin.ext w.entry l) j := by
  refine ⟨_, rfl, fun l hl j hj => ?_⟩
  have inside {k n} (a : k < n) : List.Forall₂ (· ≤ ·) (l ++ [k]) (tops (shape ++ [n])) :=
    List.forall₂_map_right_iff.2 ((List.rel_append hl (.cons a .nil)).imp fun _ _ => Nat.le_sub_one_of_lt)
  simp only [h, List.dropLast_concat, clip, if_pos (inside hj), List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some]
  rw [pick_digits 2 64 j fun u i => binaryF w.entry (tops (shape ++ [2])) 64 (i :: l ++ [u]), if_pos hj, bitsOfE_ext _ _ hj, binaryF, clip,
    if_pos (.cons (by omega) (inside (by omega)))]
  rfl

variable [Judge]
theorem wp_drawPoint {a b} {P : Bivariate} (fits : P.Fits a b) (ha : a ≤ Y) (hb : b ≤ X) (low : Y + X ≤ 388) (n : ℕ → ℕ → F) {Q}
    (go : ∀ (z : LeafV) u o, (Strictly → PointTells (Y + 1) (X + 1) n P (z [0]) (z [1])) → Q z (s.at u o)) : wp drawPoint.V s Q := by
  delta drawPoint.V; simp only [pure_bind]
  refine wp_bind (wp_work fun u o => wp_bind (wp_luckyCoins _ (fun _ => (point_tells Setting.ground.gen fits ha hb (by omega) n).trans (up_mono ?_))
    fun x u o e => wp_pure (go _ u o e)))
  unfold degreeRisk; gcongr
/-- The value of coefficients at a point. -/
def gridAt (Y X : ℕ) (n : Values) (z : Values) : F := ∑ h ∈ range Y, ∑ i ∈ range X, z [0] ^ h * z [1] ^ i * n [h, i]
/-- The coin weighs a difference Δ that was fixed before, beside the claim c. -/
theorem wp_minusPolynomial (fine : s.Fine) (reads : N.Reads) (z : LeafV) (c Δ : F) {Q} (go : ∀ (k : CoinV) (m : LeafV) s',
    Gains s s' (fun μ => -(k.val 0 * gridAt Y X (N.at μ) z)) → (∀ h < Y, ∀ i < X, m [h, i] = z [0] ^ h * z [1] ^ i) →
    (Strictly → c + k.val 0 * Δ = 0 → c = 0 ∧ Δ = 0) → Q (k, m) s') : wp (minusPolynomial.V N Y X z) s Q := by
  delta minusPolynomial.V; simp only [V.define, pure_bind]
  refine wp_bind (wp_luckyBatch (fun _ : Unit => c) (fun _ _ => Δ) fun k u o one luck => wp_bind (wp_claims (fine.at u o) reads (by linear_sum) fun s' g =>
    wp_pure (go _ _ _ (g.at.congr fun μ => ?_) (fun h a i b => clip_at₂ a b _) fun l e => ?_)))
  · simp only [gridAt, mul_sum]
    exact congrArg _ (sum_congr rfl fun h a => sum_congr rfl fun i b => by rw [clip_at₂ (mem_range.1 a) (mem_range.1 b)]; simp only [onFirst, onNone]; ring)
  · simpa using luck l (fun _ => by simpa [CoinV.entry] using e) ()

def SecretV.Bits (x : SecretV) (n w : ℕ) (μ : Meanings) : Prop := ∀ card < Setting.parameters.cards, ∀ i < n, ∀ b < w, IsBit (x.at μ 1 [card, i, b])
theorem SecretV.Bits.flat {n w μ} (h : x.Bits n w μ) : ∀ j < Setting.parameters.cards * n, ∀ b < w, IsBit (x.at μ 1 [j / n, j % n, b]) := fun j hj =>
  h _ (Nat.div_lt_of_lt_mul (mul_comm _ n ▸ hj)) _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hj)))
theorem wp_areBits (fine : s.Fine) (n w) (room : x.Squared n w) (μ r) : wp (areBits.V x n w) s fun _ s' => Tests s s' μ r (x.Bits n w μ) (x.Bits n w) := by
  delta areBits.V coinsByCard.V coinArray.V; simp only [pure_bind, bind_assoc]
  have reads := room.1
  let D (μ j b) := x.at μ 1 [j / n, j % n, b] ^ 2 - x.at μ 1 [j / n, j % n, b]
  let m := Setting.parameters.cards
  refine wp_bind (wp_luckyBatch (fun _ : Fin w => 0) (fun b j => D μ j b) fun k u o _ luck =>
    wp_bind (wp_luckyBatch (fun _ : Unit => s.worth μ + r) (fun _ b => ∑ j ∈ range (m * n), k j * D μ j b) fun k' u o _ luck' =>
    wp_bind (wp_claims (fine.at u o) reads (by linear_sum) (fun s₁ g => wp_claims g.fine reads (by linear_sum) fun s₂ g' => ?_) fun _ y y' e =>
      sum_congr rfl fun a _ => sum_congr rfl fun i u => sum_congr rfl fun j v =>
        congrArg _ (room.2 a [i, j] (.cons (mem_range.1 u) (.cons (mem_range.1 v) .nil)) y y' e))))
  refine ((g.at.trans g').congr (δ' := fun μ => ∑ b ∈ range w, k' b * ∑ j ∈ range (m * n), k j * D μ j b) fun μ => ?_).tests
    (fun l zero => (luck' l (fun _ => zero) ()).imp_right fun all card a i b j d => isBit_of_sq ?_) fun μ bits => sum_eq_zero fun b hb => ?_
  · delta Coin.shaped.V digits.V
    simp only [Pi.add_apply, zero_add, reads.power μ 2, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
      List.foldl_nil, mul_zero, ← sub_eq_add_neg, ← sum_sub_distrib, ← mul_sub, mul_sum]
    rw [sum_divMod m n fun j card i => ∑ b ∈ range w, k j * k' b * (x.at μ 1 [card, i, b] ^ 2 - x.at μ 1 [card, i, b]), sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · have := (luck l (fun b => by simpa using all b b.2) ⟨j, d⟩).2 (n * card + i) (by simp; nlinarith)
    simpa only [D, Nat.mul_add_div (show n > 0 by omega), Nat.div_eq_of_lt b, Nat.mul_add_mod, Nat.mod_eq_of_lt b, add_zero] using this
  · rw [sum_eq_zero fun j hj => ?_, mul_zero]
    rw [show D μ j b = 0 from (bits.flat _ (mem_range.1 hj) _ (mem_range.1 hb)).sq, mul_zero]
end Readable.Direct
