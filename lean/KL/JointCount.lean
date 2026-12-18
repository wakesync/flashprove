-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointCount.lean: the error of opened copies in numbers. After KL/KitsTop. -/
import KL.JointShow
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star Kits
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {bounds : Fin K.n → HidingBounds} {shows : Fin K.n → ℕ}
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
/-- For up to 2^16 copies of up to 2^15 batches each: at t turns the error is under n t / 2^156 at 2^73 queries, and under n t / 2^155 at 2^56 t + 2^73 queries. -/
theorem aboveError_le [Lifetime] {w} (makes : ∀ j, K.of (K.maker j).1 (K.maker j).2 = j) (few : K.n ≤ 2 ^ 16) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (rare : ∑ e, shows e ≤ 2 ^ 10) {q c : ℕ} (le : q ≤ Lifetime.turns * 2 ^ 50 + 2 ^ 72 ∧ c = 71 ∨ q ≤ Lifetime.turns * 2 ^ 56 + 2 ^ 73 ∧ c = 252) :
    aboveError K shows bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53) Lifetime.turns q ≤ K.n * (c * Lifetime.turns / 2 ^ 163) + 1 / 2 ^ 249 := by
  have k : K.k ≤ K.n * 2 := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective (g := fun u : _ × _ => K.of u.1 u.2) makes)
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {f : Fin K.n → ℝ≥0∞} {c : ℝ≥0∞} (u : ∀ i, f i ≤ c) : ∑ i, f i ≤ K.n * c := (Finset.sum_le_card_nsmul _ _ _ fun i _ => u i).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have two {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  have one e : shows e ≤ 2 ^ 10 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans rare
  unfold aboveError Kits.error hopError; generalize e : Kits.total .. = Q
  have := Lifetime.least
  have most : Q ≤ Lifetime.turns * 2 ^ 57 := by simp only [← e, Kits.total, Kits.turn, Node.more]; omega
  have last {a b c d e f g : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ g) (v : 2 * (1 / 2 ^ 250 : ℝ≥0∞) ≤ 1 / 2 ^ 249) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + 1 / 2 ^ 250))) ≤ K.n * g + 1 / 2 ^ 249 :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (mul_le_mul_right u K.n) v)
  dsimp only [wide]
  refine (add_le_add (add_le_add (sum (c := (c - 7 : ℕ) * Lifetime.turns / 2 ^ 163) fun e => ?_) (mul_le_mul_right (sum fun e => (small e).1) _)) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (Lifetime.turns / 2 ^ 182 : ℝ≥0∞)) ?_) (mul_le_mul_right (add_le_add
    (cast (c := Lifetime.turns * 2 ^ 88) ((add_le_add (add_le_add (two (c := 6) (d := Lifetime.turns * 2 ^ 59) (by omega) (by omega)) (two (c := 2 ^ 28 + 2) (d := Lifetime.turns * (3 * 2 ^ 57)) (by omega) (by omega))) (two (d := Lifetime.turns * 2 ^ 58) k (by omega))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (cast (c := 26 * 2 ^ 112) ((add_le_add (two (c := 5 * 2 ^ 48 + 2) (d := 5 * 2 ^ 64 + 2 ^ 17) (by omega) (by omega)) (add_le_add (add_le_add (two (d := 2 ^ 17) le_rfl (by omega)) (two (d := 2 ^ 17) k (by omega)))
      (two (d := 2 ^ 17) k (by omega)))).trans (by omega))) le_rfl)) 2))).trans (last ?_ ?_)
  all_goals
  obtain ⟨le, rfl⟩ | ⟨le, rfl⟩ := le
  all_goals
  try simp only [Kits.turn, Node.more, treeError, hidingErrorWithLinks, Compiler.hidingError, none ((min_le_right _ _).trans (room _)), none le_rfl, mul_zero, add_zero, zero_add, Nat.reduceSub]
  try grw [(small e).1, (small e).2.1, (small e).2.2, le, one e]
  try grw [rare]
  try grw [most]
  try grw [k]
  try grw [few]
  over_turns
/-- **Opened copies hide**, at the sizes of Kits.hides. -/
theorem above_hides [Lifetime] {w X lists} (good : K.Good bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) (few : K.n ≤ 2 ^ 16) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (rare : ∑ e, shows e ≤ 2 ^ 10)
    (inner : ∀ e g, ∀ place ∈ List.flatten (lists e g), place < ((K.life e).part g).copy.2.leaves) (places : ∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
    {more : _ → RandomizedOracleAlgorithm (X × Entries)} {cost} (cheap : ∀ s, (more s).QueryBound cost) {q c : ℕ} (le : q + cost ≤ Lifetime.turns * 2 ^ 50 + 2 ^ 72 ∧ c = 71 ∨ q + cost ≤ Lifetime.turns * 2 ^ 56 + 2 ^ 73 ∧ c = 252) (p) :
    Below (above (real x) x shows lists more) (above (feigned x) K.blank shows lists more) (Limits.all (fun e => (K.life e).node.takes) Lifetime.turns q p) (K.n * (c * Lifetime.turns / 2 ^ 163) + 1 / 2 ^ 249) := fun run E =>
  (above_below good valid tied matched room inner places cheap (by norm_num) (fun e => (small e).2.2.trans Lifetime.le) q p run E).trans (add_le_add le_rfl (aboveError_le good.makes few small room rare le))
end FlashProve.Compiler.Joint
