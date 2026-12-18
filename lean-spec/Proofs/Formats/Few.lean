-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.ScoresEq
import Proofs.Games.Rare

/-! The game with a seed, and the share of poor seeds, for any number of positions. -/

set_option exponentiation.threshold 600
noncomputable section
open scoped ENNReal
namespace Proofs.Formats
open Statements Finset
open KL.Ends (manyShare share)

/-- The page's game with a seed. `bad` says when an accepted output wins. -/
def RareAfterSeed (P : HolographicProtocol) (E : Commitment → Trace → Option P.Weights)
    (bad : Option P.Weights → List Token → ℕ → List Token → List Token → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (State : Type) (committer : RandomizedAlgorithm (Commitment × List Token × State))
    (adversary : State → ℕ → RandomizedAlgorithm (List Token × List Token × P.Proof)),
    committer.QueryBound n → (∀ state seed, (adversary state seed).QueryBound n') →
    Prob (do
        let ((C, text, state), trace) ← committer.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1) fun draw => .done draw.val
        let (x, y, proof) ← adversary state seed
        let accepted ← (P.verify C x y proof).toRandomized
        pure (E C trace, text, seed, x, y, accepted))
      {(extracted, text, seed, x, y, accepted) | accepted = true ∧ bad extracted text seed x y} ≤ ε (n + n')

/-- The page's verifier as a system of the implementation's. -/
@[reducible] def verifying (P : HolographicProtocol) (any : P.Proof) : VerifiableInference.ArgumentSystem :=
  ⟨P.Weights, Unit, fun _ => (), Unit, P.Proof, P.nextToken, pure (), fun _ _ => pure fun _ => false, fun _ _ _ _ => pure any,
    fun c x y π => (P.verify c x y π).toSrc⟩

variable {P : HolographicProtocol} {E : Commitment → Trace → Option P.Weights} {ε : ℕ → ℝ≥0∞}

theorem rareAfterSeed_of_src {any claim bad} (src : KL.Ends.SoundAfterSeed (verifying P any) E claim ε)
    (le : ∀ e text seed x y, bad e text seed x y → ¬ ∃ w ∈ e, claim w text seed x y) : RareAfterSeed P E bad ε := by
  intro n n' State committer adversary b b'
  refine le_trans (prob_le_src fun h => ?_) (src n n' State committer.toSrc (by simpa) (fun s t => (adversary s t).toSrc) (by simpa))
  have seed : (FlashProve.uniformBits 256).run h =
      (RandomizedAlgorithm.sample (2 ^ 256 - 1) fun draw => .done draw.val).run h := RandomizedAlgorithm.run_toSrc h (.sample _ fun d => .done d.val)
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, Src.run_bind, Src.run_pure, Src.run_step, seed,
    DeterministicAlgorithm.run_toRandomized, RandomizedAlgorithm.run_toSrc, RandomizedAlgorithm.run_withTrace_toSrc,
    DeterministicAlgorithm.evaluate_toSrc]
  exact MeasureTheory.measure_mono fun ⟨_, _, _, _, _, _⟩ k => ⟨k.1, le _ _ _ _ _ k.2⟩

theorem close_of_valid {Φ : Parameters} {w x y} (valid : Φ.ValidOutput w x y) (small : (request x y).seed < 2 ^ 256)
    (warm : (request x y).temperature = 256) (level : (request x y).score % 7 ∈ Set.Icc 1 5) :
    y ∈ closeOutputs Φ.tokens (Φ.logits w) (noiseNumber (request x y).seed) (x.drop 10) y.length ((request x y).score % 7) := by
  obtain ⟨⟨-, -, -, pos, -, -, tokens, -⟩, meets, -⟩ := valid
  have e : (request x y).text = x.drop 10 ++ y ∧ (request x y).promptLength = (x.drop 10).length := ⟨rfl, List.length_drop.symm⟩
  generalize request x y = r at *; generalize x.drop 10 = text at *
  obtain ⟨c, seed, _, _, _⟩ := r; dsimp only at *; obtain ⟨rfl, rfl⟩ := e; subst warm
  refine ⟨rfl, fun a m => tokens a (List.mem_append_right _ m), le_trans (le_of_eq ?_) (meets.trans ?_)⟩
  · rw [sum_Ico_eq_sum_range, show (text ++ y).length - 1 - (text.length - 1) = y.length by rw [List.length_append]; omega]
    refine sum_congr rfl fun i lt => ?_
    have l : ((text ++ y).take (text.length - 1 + i + 1)).length - 1 = text.length - 1 + i := by
      have := mem_range.1 lt; simp only [List.length_take, List.length_append]; omega
    have cold (t u) : noiseAt 0 0 t u = 0 := by simp [noiseAt]
    simp only [gap, l, cold, ScoresEq.noiseAt_eq, Nat.mod_eq_of_lt small, Nat.cast_zero, add_zero]
  · refine (Nat.cast_le.2 (min_le_right _ _)).trans (le_of_eq ?_)
    obtain ⟨a, b⟩ := level
    rw [List.length_append, Nat.add_sub_cancel_left]
    interval_cases c % 7 <;> simp <;> ring

/-- The implementation's argument for a seed drawn after the commitment, on the page's definitions. -/
theorem rareAfterSeed (any : P.Proof) (sound : SoundWith P E ε) (Φ : Parameters) (f : P.Weights → Φ.weights.Secret)
    (valid : ∀ w x y, P.ValidOutput w x y → Φ.ValidOutput (f w) x y) {L} (long : Φ.longest ≤ L) (s : ℕ) {bad}
    (le : ∀ e text seed x y, bad e text seed x y → let r := request x y; let g := r.score % 7
      ¬ ∃ w ∈ e, P.ValidOutput w x y ∧ (x.drop 10 = text → r.seed = seed → r.temperature = 256 → g ∈ Set.Icc 1 5 →
        let close := closeOutputs Φ.tokens (Φ.logits (f w)) (noiseNumber seed) text y.length g
        y ∈ close ∧ close.ncard < 2 ^ s * outputBound y.length g)) :
    RareAfterSeed P E bad (ε · + manyShare Φ.tokens L Φ.logits noiseNumber s) := by
  have src : VerifiableInference.SoundForWith (verifying P any) E P.ValidOutput ε :=
    Games.src_soundForWith_iff_rare.2 (by simpa only [DeterministicAlgorithm.evaluate_toSrc] using Games.soundWith_iff_rare.1 sound)
  refine rareAfterSeed_of_src (any := any) (claim := fun w text seed x y => ¬ bad (some w) text seed x y)
    (KL.Ends.afterSeed src _ (fun w text => le_iSup_of_le (f w) (le_iSup_of_le text le_rfl)) fun w text seed lt x y v good b => ?_)
    fun e text seed x y b ⟨w, m, k⟩ => k (Option.mem_def.1 m ▸ b)
  refine le _ _ _ _ _ b ⟨w, rfl, v, ?_⟩
  rintro rfl rfl warm level
  obtain ⟨q, m, g, bits⟩ := ScoresEq.levels _ level
  obtain ⟨-, -, -, pos, -, short, tokens, -⟩ := (valid w x y v).1
  have some_ : x.drop 10 ≠ [] := List.length_pos_iff.1 (pos.trans_eq List.length_drop.symm)
  refine ⟨close_of_valid (valid w x y v) lt warm level, not_le.1 fun many => good
    ⟨⟨some_, fun a k => tokens a (List.mem_append_left _ k)⟩, y.length, List.length_append.ge.trans (short.trans long), q, m, ?_⟩⟩
  rwa [ScoresEq.close_eq _ _ _ _ some_, bits, ← g, ← pow_add, add_comm] at many

/-- The implementation's count of tables, for the page's weights. -/
theorem manyShare_small (Φ : Parameters) (tokens : Φ.tokens ≤ 2 ^ 18) (entries : Φ.weights.rows * Φ.weights.columns ≤ 2 ^ 64)
    {L s rare : ℕ} (short : L ≤ 2 ^ 21) (small : s ≤ 128) (below : rare ≤ 2 ^ 127) :
    2 ^ rare * {N : KL.Ends.NoiseTables L Φ.tokens | 20 * L / 2 ^ s < manyShare Φ.tokens L Φ.logits N.read s}.ncard ≤
      Nat.card (KL.Ends.NoiseTables L Φ.tokens) := by
  have : NeZero modulus := ⟨by decide +kernel⟩
  let read (w : Φ.weights.Secret) (x : Fin Φ.weights.rows × Fin Φ.weights.columns) := w.1 x.1 x.2
  have inj : read.Injective := fun u w e => Subtype.ext (funext₂ fun a b => congrFun e (a, b))
  let _ := Fintype.ofInjective read inj
  have most := KL.Ends.mostTables (P := L) (k := s) (c := rare) Φ.logits tokens (by omega) (by
    have two {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
    have c := Fintype.card_le_of_injective read inj
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at c
    replace c := c.trans ((Nat.pow_le_pow_left (show modulus ≤ 2 ^ 128 by decide +kernel) _).trans_eq (pow_mul ..).symm)
    have d := (Nat.pow_le_pow_left (show Φ.tokens + 1 ≤ 2 ^ 19 by omega) L).trans_eq (pow_mul ..).symm
    have e := two (show 128 ≤ 256 - s by omega)
    have f : 128 * (Φ.weights.rows * Φ.weights.columns) + (19 * L + 24) + rare ≤ 2 * 2 ^ (256 - s) := by omega
    generalize 2 ^ (256 - s) = M at f ⊢
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul c (Nat.mul_le_mul d (show _ ≤ 2 ^ 24 by omega)))).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]; exact two f)
  rw [le_div_iff₀' (by positivity), ← Nat.card_eq_fintype_card] at most
  simp only [not_le] at most
  exact_mod_cast most

end Proofs.Formats
