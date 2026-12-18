-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysLinked.lean: statements 4 and 5 for one copy of the weights under the safeguards of several kits, with links. 1 and 3 are those of KL/FinalKeysMany. -/
import KL.KeysLinkProof
import KL.KeysLinkedTop
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference ENNReal in
theorem KL.Band.Lends.hidesLinked {p} [Big p] {B : Band p} (lends : B.Lends) {R : B.Links} {admits : B.Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε) (firm' : R.Firm w start ε)
    {x : B.model.Root × ∀ k, (B.guard k).Root} (met : ∀ k m l, admits k m l → (B.C k).Met (B.mix k (x.1, x.2 k)) m l) {budget bounds sizes once asks opens} (good : (R.keys admits fun k => (B.C k).shade).Good budget x bounds sizes once asks opens) (some : Nonempty (Fin B.n)) (turns q a) :
    ((R.keys (fun _ _ _ => True) fun k => (B.C k).real).service budget x).world.SimulatedBy ((R.keys (fun _ _ _ => True) fun k => (B.C k).shade).simulator budget) (fun y => PMF.pure ((B.shade admits).tells x y))
      (Limits.withLinks ⟨fun m => admits m.1 m.2, turns, q, a⟩) ((B.shade admits).errorLinked budget bounds sizes once asks turns q) := by
  have k := lends.simulatedLinked r firm firm' met (Keys.hidesLinked good some turns q a)
  rw [← Keys.Links.service_admitting (R.keys (fun _ _ _ => True) fun k => (B.C k).real) admits, ← Keys.Links.simulator_admitting (R.keys (fun _ _ _ => True) fun k => (B.C k).shade) admits]
  exact k
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
/-- **The error of hiding** after so many turns, with so many links. -/
def linkedError (turns links : ℕ) : ℝ≥0∞ := (turns + 8 * links + 2 ^ 9 : ℕ) ^ 2 / 2 ^ 165
set_option exponentiation.threshold 600 in
theorem linkedError_le {turns links : ℕ} (few : turns + 8 * links ≤ 2 ^ 18) : linkedError turns links ≤ 1 / 2 ^ 128 := by
  unfold linkedError; grw [few]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
set_option exponentiation.threshold 600 in
theorem Proof.smallLinked {K : Keys ℕ ℕ} {budget : LinkBudget} {b q opens spare : ℕ} (few : K.n ≤ 16) (leaves : K.leaves = 2 ^ 35) (fewer : q ≤ 2 ^ 64 + b * 2 ^ 51 + 2 ^ 58) :
    K.errorLinked budget ⟨opens, budget.batches, spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) b q + 1 / 2 ^ 250 ≤ linkedError b budget.links := by
  have none : overload 1 budget.batches (min b budget.batches) = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans (min_le_right ..)))) (lt_irrefl _)
  have real {x : ℝ≥0∞} {y : ℝ} (a : x ≠ ∞) (e : x.toReal ≤ y) : x ≤ ENNReal.ofReal y := (ENNReal.le_ofReal_iff_toReal_le a (ENNReal.toReal_nonneg.trans e)).2 e
  let l := budget.links; let z : ℝ := ((b : ℝ) + 8 * l + 2 ^ 9) ^ 2
  have p : (0 : ℝ) ≤ b ∧ (0 : ℝ) ≤ l ∧ (0 : ℝ) ≤ b * b ∧ (0 : ℝ) ≤ b * l ∧ (0 : ℝ) ≤ l * l := ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have one : Keys.linkedError ⟨opens, budget.batches, spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ budget b
      (q + (K.firstCost budget ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ + b * Keys.turnCost ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ (2 ^ 54))) ≤ ENNReal.ofReal (z * 3 / 2 ^ 172) := by
    simp only [Keys.linkedError, Keys.firstCost, Keys.turnCost, hidingErrorWithLinks, none, mul_zero, add_zero]
    grw [fewer, few]
    refine real (by finiteness) ?_
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, z, l] at p ⊢
    linarith [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  have two : K.lateError budget ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) b q ≤ ENNReal.ofReal (z / 2 ^ 180) := by
    simp only [Keys.lateError, Keys.guessBound, Keys.aheadCost, leaves, Nat.clog_pow 2 35 one_lt_two]
    grw [fewer, few]
    refine real (by finiteness) ?_
    simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, z, l] at p ⊢
    linarith [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  unfold Keys.errorLinked linkedError
  grw [one, two, few]
  have : 0 ≤ z := by positivity
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast, ENNReal.toReal_ofReal]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, z, l] at p ⊢
  linarith [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
open Sets.Proof
/-- If all kits read equally many places in batches and in links, each budget that all staffs allow serves the holder of the copy. -/
theorem Keeper.renews_of (few : last < 16) (same : ∀ kit, ((keeper.staff kit).planned 0).opens = ((keeper.staff 0).planned 0).opens ∧ (keeper.staff kit).links.opens = (keeper.staff 0).links.opens) (each : ∀ kit, (keeper.staff kit).Renews budget) : keeper.Renews budget :=
  ⟨few, fun kit => ⟨Nat.mul_le_mul (Finset.sup_le fun k _ => ((same k).1.trans (same kit).1.symm).le) (each kit).2.2, (Nat.mul_le_mul_left _ (Finset.sup_le fun k _ => ((same k).2.trans (same kit).2.symm).le)).trans (each kit).1⟩⟩
end KL.Final.Sets
