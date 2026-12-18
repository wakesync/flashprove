-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsTop.lean: copies on common masters have zero knowledge in one view. -/
import KL.KitsNear
import KL.Lifetime
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {bounds : Fin K.n → HidingBounds}
variable (K bounds) in
/-- The compiler's error for each copy and each master's tree, drops, and values that meet. -/
def error (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := let Q := total K once (turn sizes once asks) b q; let N := K.n * 2 * (2 * moves + 1); let C := K.n * once + (K.k * once + K.n * 2 * (once + 1))
  K.hopError bounds sizes moves once asks b (q + (K.k * (0 + once) + (K.k * 0 + K.n * 2 * once))) + (8 * (b + 1) + 4) * ∑ e, (bounds e).abort + (K.k * treeError once (Q + K.n * 2 * once + K.k * once) +
    2 * ((K.k * 3 * (2 * Q + K.k * 3) + N * (2 * Q + N) + K.k * (Q + K.k) : ℕ) * (1 / 2 ^ 256) + ((C * C + (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k) : ℕ) * (1 / 2 ^ 256) + 1 / 2 ^ 250)))
theorem below {sizes moves once asks} (good : K.Good bounds sizes moves once asks) {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) {b} (most : ∀ e, (K.life e).batches ≤ b) (q p) :
    Below (K.service x).world (K.program.world (leakOfAll fun e => (K.life e).node.tells (x e))) (Limits.all (fun e => (K.life e).node.takes) b q p) (K.error bounds sizes moves once asks b q) := by
  have first := same_start (plainly (K.service x)) (a := (K.service x).start) (b := (served (real x) x).start) (fun h => (Ride.run_bind ..).trans ((congrArg _ (funext fun μ => (Ride.run_bind ..).trans
    ((congrArg (PMF.bind · _) (each_map (h := h) _ fun _ => Ride.run_map ..)).trans ((PMF.bind_map ..).trans (Ride.run_bind ..).symm)))).trans (Ride.run_bind ..).symm)) (Limits.all (fun e => (K.life e).node.takes) b q p)
  have last := same_start (feigning x) (a := (served (feigned x) K.blank).start) (b := K.program.begin _) (fun h => Eq.symm ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans ((congrArg _ (funext fun μ =>
    (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_map (h := h) _ fun _ => Ride.run_map ..)).trans ((PMF.bind_map ..).trans (Ride.run_bind ..).symm))))).trans (Ride.run_bind ..).symm))))
    (Limits.all (fun e => (K.life e).node.takes) b q p)
  refine fun run E => (first run E).trans ((add_zero _).trans_le (le_trans ?_ (add_le_add (show Pr ((served (feigned x) K.blank).experiment run.scheduler run.adversary run.batchCount) E ≤ _ from (last run E).trans_eq (add_zero _)) le_rfl)))
  choose π turns using matched
  let μ := K.fixed moves
  let mid {c} (φ : _ → Layer.State c) x u y v (w : _ × _ × (Fin K.k → Tail)) := Pr (middle φ run x u (points w.1) (tosses w.2.1) (more once y v w.1 w.2.1))
  let t (w : (Key K.k → Digest) × (Key (K.n * 2) → Digest) × (Fin K.k → Tail)) j (_ : List Bytes) := w.2.2 j
  let t' (w : (Key K.k → Digest) × (Key (K.n * 2) → Digest) × (Fin K.k → Tail)) j s := π (tosses w.2.1) (points w.1) j s (w.2.2 j)
  have sum {f : Fin K.n → _ → ℝ≥0∞} (le : ∀ e, expect μ (f e) ≤ 2 * (bounds e).abort) : expect μ (fun w => ∑ e, f e w) ≤ 2 * ∑ e, (bounds e).abort := by
    simp only [expect, Finset.mul_sum] at le ⊢
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]; exact Finset.sum_le_sum fun e _ => le e
  have drops := sum (mean_lost good (fun e => .inl (valid e)) fun _ _ _ _ => 1)
  have drops' := sum (mean_lost good (x := K.blank) (fun e => .inr rfl) fun L L' => π (tosses L') (points L))
  have turned : expect μ (fun w => mid (feigned x) K.blank (t' w) K.blank (t' w) w (Keyed.Gives E)) = expect μ fun w => mid (feigned x) K.blank (t w) K.blank (t w) w (Keyed.Gives E) := by
    simp only [μ, mid, fixed, expect_bind, expect_map, ← prob_quiet tails_quiet]
    refine expect_congr _ fun L => expect_congr _ fun L' => MeasureTheory.lintegral_congr fun h => ?_
    rw [Ride.run_bind, Ride.run_bind, event_bind, event_bind, ← tails_turned (fun j => π (tosses L') (points L) j (K.strings h (K.maker j).1)) fun a => eventProbability ((middle _ _ _ (t (L, L', a)) ..).run h) _]
    exact expect_congr _ fun a => congrArg (eventProbability · _) (middle_congr run good fun e c => by simp only [t, t', strings_eq, (turns _ _ e c).1])
  refine (flip (μ := μ) (fun w => (add_comm ..).trans (prob_compl ..)) (prob_compl ..) (served_ge run good (tame_real good x) tied Eᶜ)).trans ?_
  have one w := (show mid (real x) x (t w) x (t w) w (Keyed.Gives Eᶜ)ᶜ ≤ _ from (prob_mono fun h => event_mono (F := Keyed.Gives E ∪ {none}) _ fun o _ m => by cases o <;> simp_all [Keyed.Gives]).trans (prob_union ..)).trans (add_le_add
    ((tree_step run good (tame_real good x) (y := K.blank) (v := t' w) (fun S j => by
      have k := (turns (tosses w.2.1) (points w.1) (K.maker j).1 (K.maker j).2).2 (S (K.maker j).1) (w.2.2 j); rw [good.makes] at k
      exact ⟨k.1, fun _ => congrArg _ k.2⟩) _).trans (add_le_add ((hop good valid (tails' := t' w) (fun e c s => ((turns _ _ e c).2 s _).imp_left fun k => funext fun place => ite_congr rfl (fun m => k place (by
        obtain ⟨l, m, n⟩ := List.mem_flatten.1 m; exact List.mem_flatten.2 ⟨l, List.mem_flatMap.2 ⟨(e, c), by cases c <;> simp, by rwa [if_pos rfl]⟩, n⟩)) fun _ => rfl) (more_asks _ _ _ _ good) most run E).trans
      (add_le_add (add_le_add le_rfl (middle_none _ run _ good ..)) le_rfl)) le_rfl)) (middle_none _ run _ good ..))
  have expect_const_mul (a : ℝ≥0∞) f : expect μ (fun w => a * f w) = a * expect μ f := by simp only [expect, mul_left_comm _ a, ENNReal.tsum_mul_left]
  refine (add_le_add (expect_mono _ one) le_rfl).trans ?_
  simp only [expect_add, expect_const, Finset.sum_add_distrib, mul_add (2 * _ : ℝ≥0∞) (∑ _, _), expect_const_mul]
  erw [turned]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (served_ge run good (tame_feigned good x) good.tied E) (add_le_add drops' le_rfl)) (add_le_add le_rfl (add_le_add (mul_le_mul_right drops _) (mul_le_mul_right drops' _)))) le_rfl)
    (add_le_add drops le_rfl)) le_rfl).trans_eq ?_
  simp only [error, Limits.all]; ring
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
/-- **Zero knowledge of copies on common masters**, for up to 2^16 copies of up to 2^15 batches each. -/
theorem hides [Lifetime] {w} (good : K.Good bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) (few : K.n ≤ 2 ^ 16) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) (p) :
    Below (K.service x).world (K.program.world (leakOfAll fun e => (K.life e).node.tells (x e))) (Limits.all (fun e => (K.life e).node.takes) Lifetime.turns (2 ^ 64) p) (K.n * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249) := fun run E => by
  refine (below good valid tied matched (fun e => (small e).2.2.trans Lifetime.le) _ p run E).trans (add_le_add le_rfl ?_)
  have k : K.k ≤ K.n * 2 := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective (g := fun u : _ × _ => K.of u.1 u.2) good.makes)
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {f : Fin K.n → ℝ≥0∞} {c : ℝ≥0∞} (u : ∀ i, f i ≤ c) : ∑ i, f i ≤ K.n * c := (Finset.sum_le_card_nsmul _ _ _ fun i _ => u i).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have two {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  have := Lifetime.least
  have most : total K (2 ^ 48) (turn ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 48) (2 ^ 53)) Lifetime.turns (2 ^ 64) ≤ Lifetime.turns * 2 ^ 55 := by simp only [total, turn]; omega
  unfold error; generalize total .. = Q at most
  have last {a b c d e f : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ Lifetime.turns / 2 ^ 157) (v : 2 * (1 / 2 ^ 250 : ℝ≥0∞) ≤ 1 / 2 ^ 249) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + 1 / 2 ^ 250))) ≤ K.n * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249 :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add ((mul_le_mul_right u K.n).trans_eq (mul_div_assoc ..).symm) v)
  refine (add_le_add (add_le_add (sum (c := 57 * Lifetime.turns / 2 ^ 163) fun e => ?_) (mul_le_mul_right (sum fun e => (small e).1) _)) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (Lifetime.turns / 2 ^ 182 : ℝ≥0∞)) ?_) (mul_le_mul_right (add_le_add
    (cast (c := Lifetime.turns * 2 ^ 87) ((add_le_add (add_le_add (two (c := 6) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega)) (two (c := 2 ^ 29) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega))) (two (d := Lifetime.turns * 2 ^ 56) k (by omega))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (cast (c := 26 * 2 ^ 112) ((add_le_add (two (c := 5 * 2 ^ 48 + 2) (d := 5 * 2 ^ 64 + 2 ^ 17) (by omega) (by omega)) (add_le_add (add_le_add (two (d := 2 ^ 17) le_rfl (by omega)) (two (d := 2 ^ 17) k (by omega)))
      (two (d := 2 ^ 17) k (by omega)))).trans (by omega))) le_rfl)) 2))).trans (last ?_ ?_)
  all_goals
  try simp only [turn, treeError, hidingErrorWithLinks, Compiler.hidingError, none ((min_le_right _ _).trans (good.life _).plain.2.2.1), none le_rfl, mul_zero, add_zero, zero_add]
  try grw [(small e).1, (small e).2.1, (small e).2.2]
  try grw [most]
  try grw [k, few]
  over_turns
end FlashProve.Compiler.Kits
