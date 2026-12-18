-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Bad.lean: the chance that a digest passes a test of w bits, alone and joined with another event.
-/
import HashCoreProof.FS.BadCells
noncomputable section
open scoped Classical ENNReal
open VerifiableInference
namespace HashCore.Game

/-- The answers on U' in two rounds: those off U first. -/
theorem ch_split {U U' : Set Bytes} {E : Set Fn} (s : U ⊆ U') (φ : Fn → ℝ≥0∞)
    (h : ∀ g, avg (fun a : Sh → Dig => if mix U (ext a) g ∈ E then 1 else 0) ≤ φ g) (g : Fn) :
    avg (fun a : Sh → Dig => if mix U' (ext a) g ∈ E then 1 else 0) ≤ avg fun b : Sh → Dig => φ (mix U' (ext b) g) := by
  let sw : (Sh → Dig) × (Sh → Dig) → (Sh → Dig) × (Sh → Dig) := fun z =>
    (fun y => if y.1 ∈ U then z.1 y else z.2 y, fun y => if y.1 ∈ U then z.2 y else z.1 y)
  have inv : Function.Involutive sw := fun z => by
    ext y <;> by_cases m : y.1 ∈ U <;> simp [sw, m]
  let F : (Sh → Dig) → ℝ≥0∞ := fun a => if mix U' (ext a) g ∈ E then 1 else 0
  have e1 : avg F = avg fun z : (Sh → Dig) × (Sh → Dig) => F z.1 := by
    rw [avg_prod]; exact (avg_const _).symm
  show avg F ≤ _
  rw [e1, ← avg_equiv inv.toPerm, avg_prod]
  refine avg_mono fun b => le_trans (le_of_eq (congrArg avg (funext fun a => ?_))) (h (mix U' (ext b) g))
  have : mix U' (ext (sw (a, b)).1) g = mix U (ext a) (mix U' (ext b) g) := by
    funext y
    by_cases m : y ∈ U
    · simp [mix, ext, sw, m, s m]
    · simp [mix, ext, sw, m]
  simp only [F, Function.Involutive.coe_toPerm, this]

theorem avg_mul_const {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (c : ℝ≥0∞) : avg (fun i => f i * c) = avg f * c := by
  simp only [avg, Finset.sum_mul, mul_assoc]

/-- At most 2 ^ (256 - w) digests pass a test of w bits. -/
theorem card_passes {w : ℕ} (hw : w ≤ 256) : (Finset.univ.filter fun d : Dig => passes w d = true).card ≤ 2 ^ (256 - w) := by
  rw [← Finset.card_range (2 ^ (256 - w))]
  refine Finset.card_le_card_of_injOn (fun d => d.toNat / 2 ^ w) (fun d _ => ?_) fun d hd d' hd' e => ?_
  · simp only [Finset.coe_range, Set.mem_Iio]
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hw]
    exact d.isLt
  · have a : d.toNat % 2 ^ w = 0 := by simpa [passes] using (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
    have a' : d'.toNat % 2 ^ w = 0 := by simpa [passes] using (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
    have e : d.toNat / 2 ^ w = d'.toNat / 2 ^ w := e
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod d.toNat (2 ^ w), ← Nat.div_add_mod d'.toNat (2 ^ w), e, a, a']

/-- A test of w bits takes a factor 2 ^ w away. -/
theorem avg_passes {w : ℕ} (hw : w ≤ 256) (B : ℝ≥0∞) :
    avg (fun d : Dig => if passes w d = true then 2 ^ w * B else 0) ≤ B := by
  have : (fun d : Dig => if passes w d = true then 2 ^ w * B else 0)
      = fun d => (if passes w d = true then 1 else 0) * (2 ^ w * B) := funext fun d => by split <;> simp
  rw [this, avg_mul_const, avg, ← Finset.mul_sum, Finset.sum_boole, card_bitVec, ← mul_assoc]
  refine mul_le_of_le_one_left zero_le ?_
  have c : ((Finset.univ.filter fun d : Dig => passes w d = true).card : ℝ≥0∞) ≤ 2 ^ (256 - w) := by
    exact_mod_cast card_passes hw
  rw [mul_assoc]
  refine (mul_le_mul_right (mul_le_mul_left c _) _).trans (le_of_eq ?_)
  rw [← pow_add, Nat.sub_add_cancel hw, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- **Test and coins are independent answers**: an event of chance 2 ^ w B whatever y's answer is, joined with the test of
y's answer, has chance B. -/
theorem ch_test {U : Set Bytes} {E : Set Fn} {B : ℝ≥0∞} {w : ℕ} (hw : w ≤ 256) {y : Bytes} (hy : y ∈ U) (sy : y.length ≤ 64)
    (h : Ch {z | z ∈ U ∧ z ≠ y} E (2 ^ w * B)) : Ch U {g | passes w (g y) = true ∧ g ∈ E} B := fun g => by
  refine (ch_split (U := {z | z ∈ U ∧ z ≠ y}) (fun _ m => m.1) (fun g => if passes w (g y) = true then 2 ^ w * B else 0)
    (fun g => ?_) g).trans ?_
  · have e : ∀ a : Sh → Dig, mix {z | z ∈ U ∧ z ≠ y} (ext a) g y = g y := fun a => if_neg fun m => m.2 rfl
    split
    · exact (avg_mono fun a => ind_mono fun m => m.2).trans (h g)
    · next n => exact avg_le fun a => by rw [if_neg fun m => n (e a ▸ m.1)]
  · have e : ∀ b : Sh → Dig, mix U (ext b) g y = b ⟨y, sy⟩ := fun b => by simp [mix, ext, hy, sy]
    simp only [e]
    have := avg_marginal (I := Unit) (J := Sh) (fun _ => ⟨y, sy⟩) (fun _ _ _ => rfl)
      fun a => if passes w (a ()) = true then 2 ^ w * B else 0
    refine this.le.trans (le_trans (le_of_eq ?_) (avg_passes hw B))
    exact avg_equiv (Equiv.funUnique Unit Dig) fun d => if passes w d = true then 2 ^ w * B else 0

end HashCore.Game
