-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainTop.lean: copies with further tries, under several seals of one tree, have zero knowledge in one view. A step: the real world is near the feigned one. The service is KL/FinalAgain's. After KL/KitsTop. -/
import KL.AgainNear
import KL.AgainHop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.Twice
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open HashCore.Hide.Twin2.Addr (labLaw)
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
open Again (Plan)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {bounds : Fin K.n → HidingBounds}
variable (D bounds) in
def error (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := let Q := total D once (turn sizes once asks) b q; let N := D.count * (2 * (moves + 1) + 1); let C := K.n * once + (K.k * once + D.count * (2 * once + 1))
  Again.hopError D bounds sizes moves once asks b (q + (K.k * (0 + once) + (K.k * 0 + D.count * once))) + (8 * (b + 1) + 4) * ∑ e, (D.tries e + 1 : ℕ) * (bounds e).abort + (K.k * treeError once (Q + D.count * once + K.k * once) +
    2 * ((K.k * 3 * (2 * Q + K.k * 3) + N * (2 * Q + N) + K.k * (Q + K.k) : ℕ) * (1 / 2 ^ 256) + ((C * C + (D.count * D.count + D.count * D.count + K.k * K.k) : ℕ) * (1 / 2 ^ 256) + 1 / 2 ^ 250 + (K.k * K.k : ℕ) * (1 / 2 ^ 256))))
variable {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : D.Tied x) (matched : D.Matched x) (f : D.Files → X) {show₁ show₂ : Joint.Begun D.kits → RA X}
  (shows : ∀ h w, (show₁ w).run h = ((D.further x w).run h).map f) (shows' : ∀ h w, (show₂ w).run h = ((D.further K.blank w).run h).map f)
include valid tied matched shows shows'
theorem below {sizes moves once asks} (fine : D.Good bounds sizes moves once asks) {b} (most : ∀ e, (K.life e).batches ≤ b) {q p} (run : Run (K.face.also X) (Limits.all (fun e => (K.life e).node.takes) b q p)) (E) :
    Pr ((Joint.extended (K := D.kits) (c := plainly (K.service x)) (real (K := K) x) x show₁).experiment run.scheduler run.adversary run.batchCount) E ≤
      Pr ((Joint.extended (K := D.kits) (c := feigning (K := K) x) (feigned (K := K) x) K.blank show₂).experiment run.scheduler run.adversary run.batchCount) E + error D bounds sizes moves once asks b q := by
  have good := fine.kits
  choose π turns using matched
  let μ := fixed D moves
  let mid {c} (φ : _ → Layer.State c) x u y v (w : _ × _ × (Fin K.k → Tail)) := Pr (Again.middle φ f run x u (points w.1) (tosses w.2.1) (more once y v w.1 w.2.1))
  let t (w : (Key K.k → Digest) × (Key D.count → Digest) × (Fin K.k → Tail)) j (_ : List Bytes) := w.2.2 (D.tree j)
  let t' (w : (Key K.k → Digest) × (Key D.count → Digest) × (Fin K.k → Tail)) j s := π (tosses w.2.1) (points w.1) (D.tree j) s (w.2.2 (D.tree j))
  have sum {f : Fin K.n → _ → ℝ≥0∞} {g : Fin K.n → ℝ≥0∞} (le : ∀ e, expect μ (f e) ≤ 2 * g e) : expect μ (fun w => ∑ e, f e w) ≤ 2 * ∑ e, g e := by
    simp only [expect, Finset.mul_sum] at le ⊢
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]; exact Finset.sum_le_sum fun e _ => le e
  have drops := sum (mean_lost fine (fun e => .inl (valid e)) fun _ _ _ _ => 1)
  have drops' := sum (mean_lost fine (x := K.blank) (fun e => .inr rfl) fun L L' => π (tosses L') (points L))
  have meets := (event_eq ..).symm.trans_le (points_apart (D := D) (moves := moves))
  have none {c} (φ : _ → Layer.State c) x u w : mid φ x u x u w {none} ≤ _ + Set.indicator {w | ¬ (points w.1).Injective} 1 w := if far : (points w.1).Injective then le_add_right (middle_none φ f run x fine u w.1 w.2.1 far)
    else le_add_left ((FlashProve.Proof.prob_le_one ..).trans_eq (Set.indicator_of_mem (by exact far) 1).symm)
  have turned : expect μ (fun w => mid (feigned x) K.blank (t' w) K.blank (t' w) w (Keyed.Gives E)) = expect μ fun w => mid (feigned x) K.blank (t w) K.blank (t w) w (Keyed.Gives E) := by
    simp only [μ, mid, fixed, expect_bind, expect_map, ← prob_quiet tails_quiet]
    refine expect_congr _ fun L => expect_congr _ fun L' => MeasureTheory.lintegral_congr fun h => ?_
    rw [Ride.run_bind, Ride.run_bind, event_bind, event_bind, ← tails_turned (fun j => π (tosses L') (points L) j (K.strings h (K.maker j).1)) fun a => eventProbability ((Again.middle _ _ _ _ (t (L, L', a)) ..).run h) _]
    exact expect_congr _ fun a => congrArg (eventProbability · _) (middle_congr run fine fun e c => by simp only [t, t', strings_eq, (turns _ _ e c).1])
  refine (flip (μ := μ) (fun w => (add_comm ..).trans (prob_compl ..)) (prob_compl ..) (served_ge run fine (tame_real good x) tied shows Eᶜ)).trans ?_
  have tree w : mid (real x) x (t w) x (t w) w (Keyed.Gives E) ≤ mid (real x) x (t w) K.blank (t' w) w (Keyed.Gives E) + _ := tree_step run fine (tame_real good x) (fun S j => by
    have k := (turns (tosses w.2.1) (points w.1) (K.maker j).1 (K.maker j).2).2 (S (K.maker j).1) (w.2.2 (D.tree j)); rw [good.makes] at k
    refine ⟨fun place m => k.1 place ?_, fun _ => congrArg _ k.2⟩
    obtain ⟨l, u, -⟩ := List.mem_flatten.1 m; obtain ⟨p, -, v⟩ := List.mem_flatMap.1 u
    split at v; swap; · cases v
    rename_i e; rwa [← e, (fine.trees _).1, e]) _
  have leap w : mid (real x) x (t w) K.blank (t' w) w (Keyed.Gives E) ≤ mid (feigned x) K.blank (t' w) K.blank (t' w) w (Keyed.Gives E) + mid (feigned x) K.blank (t' w) K.blank (t' w) w {.none} + _ :=
    Again.hop fine valid (fun p s => ((turns _ _ p.1.1 p.2).2 s _).imp_left fun k => funext fun place => ite_congr rfl (fun m => k place (by
      obtain ⟨l, m, n⟩ := List.mem_flatten.1 m; exact List.mem_flatten.2 ⟨l, List.mem_flatMap.2 ⟨p, by simp, by rwa [if_pos rfl]⟩, n⟩)) fun _ => rfl) (more_asks _ _ _ _ good) most f run E
  have one w := (show mid (real x) x (t w) x (t w) w (Keyed.Gives Eᶜ)ᶜ ≤ _ from (prob_mono fun h => event_mono (F := Keyed.Gives E ∪ {.none}) _ fun o _ m => by clear * - m; cases o <;> simp_all [Keyed.Gives]).trans (prob_union ..)).trans (add_le_add
    ((tree w).trans (add_le_add ((leap w).trans (add_le_add (add_le_add le_rfl (none _ _ _ w)) le_rfl)) le_rfl)) (none _ _ _ w))
  have expect_const_mul (a : ℝ≥0∞) f : expect μ (fun w => a * f w) = a * expect μ f := by simp only [expect, mul_left_comm _ a, ENNReal.tsum_mul_left]
  refine (add_le_add (expect_mono _ one) le_rfl).trans ?_
  simp only [expect_add, expect_const, Finset.sum_add_distrib, mul_add (2 * _ : ℝ≥0∞) (∑ _, _), expect_const_mul]
  erw [turned]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (served_ge run fine (tame_feigned good x) fine.tied shows' E) (add_le_add (add_le_add drops' le_rfl) meets)) (add_le_add le_rfl (add_le_add (mul_le_mul_right drops _) (mul_le_mul_right drops' _)))) le_rfl)
    (add_le_add (add_le_add drops le_rfl) meets)) le_rfl).trans_eq ?_
  simp only [error, Limits.all]; ring
end FlashProve.Compiler.Kits.Twice
