-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Guess.lean: what a party can learn of a secret from a bounded leak. -/
import Face.Service
set_option autoImplicit false
open scoped ENNReal
noncomputable section
namespace VerifiableInference
variable {W : Type} [Fintype W] {α β : Type}

theorem sum_bind_le (p : PMF α) (q : W → α → PMF β) (s : W → Set β) (c : ℝ≥0∞) (h : ∀ a, ∑ w, (q w a).toOuterMeasure (s w) ≤ c) :
    ∑ w, (p.bind (q w)).toOuterMeasure (s w) ≤ c := by
  simp only [PMF.toOuterMeasure_bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc ∑' a, ∑ w, p a * (q w a).toOuterMeasure (s w) ≤ ∑' a, p a * c := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [← Finset.mul_sum]; gcongr; exact h a
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem sum_bind_few (T : Finset α) (p : W → PMF α) (in_T : ∀ w, (p w).support ⊆ T) (q : W → α → PMF β) (s : W → Set β) (c : ℝ≥0∞)
    (h : ∀ a, ∑ w, (q w a).toOuterMeasure (s w) ≤ c) : ∑ w, ((p w).bind (q w)).toOuterMeasure (s w) ≤ T.card * c := by
  simp only [PMF.toOuterMeasure_bind_apply]
  calc ∑ w, ∑' a, p w a * (q w a).toOuterMeasure (s w) ≤ ∑ w, ∑ a ∈ T, (q w a).toOuterMeasure (s w) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [tsum_eq_sum (s := T) fun a n => by rw [(p w).apply_eq_zero_iff a |>.2 fun m => n (in_T w m), zero_mul]]
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_of_le_one_left' ((p w).coe_le_one a)
    _ = ∑ a ∈ T, ∑ w, (q w a).toOuterMeasure (s w) := Finset.sum_comm
    _ ≤ T.card * c := (Finset.sum_le_sum fun a _ => h a).trans (by rw [Finset.sum_const, nsmul_eq_mul])

variable {I : Interface} {AtBatch AtPart : Type} (simulator : ServiceSimulator I AtBatch AtPart) (leak : W → Batch I.Mode → PMF (AtBatch × AtPart))
  (told : Batch I.Mode → Finset (AtBatch × AtPart)) {values : ℕ}

theorem guesses_steps (some : 1 ≤ values) (count : ℕ) (scheduler : ServiceView I → Option (Batch I.Mode)) (few : ∀ view, ∀ batch ∈ scheduler view, (told batch).card ≤ values)
    (tells : ∀ view, ∀ batch ∈ scheduler view, ∀ secret, (leak secret batch).support ⊆ told batch) (guess : ServiceView I → W) (adversary : Adversary I) :
    ∀ (remaining : ℕ) (view : ServiceView I) (state : simulator.State × List AtPart),
    ∑ w, (World.steps (simulator.world (leak w) count) scheduler adversary remaining view state).toOuterMeasure {v | guess v = w} ≤ (values : ℝ≥0∞) ^ remaining := by
  classical
  have one (view : ServiceView I) (n : ℕ) : ∑ w, (PMF.pure view).toOuterMeasure {v | guess v = w} ≤ (values : ℝ≥0∞) ^ n := by
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact one_le_pow₀ (by exact_mod_cast some)
  induction adversary with
  | stop => exact fun n v _ => one v n
  | query input next ih =>
    intro n v s
    exact sum_bind_le (simulator.world (leak (guess v)) count |>.query s input) (fun w a => World.steps (simulator.world (leak w) count) scheduler (next a.1) n { v with queryLog := v.queryLog ++ [(input, a.1)] } a.2) _ _ fun a => ih _ _ _ _
  | sample bound next ih =>
    intro n v s
    exact sum_bind_le (PMF.uniformOfFintype (Fin (bound + 1))) (fun w a => World.steps (simulator.world (leak w) count) scheduler (next a) n { v with randomSamples := v.randomSamples ++ [a.val] } s) _ _ fun a => ih _ _ _ _
  | askPart batch ask next ih =>
    intro n v s
    exact sum_bind_le ((simulator.world (leak (guess v)) count).part s batch ask) (fun w a => World.steps (simulator.world (leak w) count) scheduler (next a.1) n { v with parts := v.parts ++ [(batch, ask, a.1)] } a.2) _ _ fun a => ih _ _ _ _
  | nextBatch next ih =>
    intro n v s
    cases n with
    | zero => exact one v 0
    | succ n =>
      simp only [World.steps]
      cases e : scheduler v with
      | none => exact one v _
      | some batch =>
        rw [pow_succ']
        refine le_trans ?_ (mul_le_mul' (show ((told batch).card : ℝ≥0∞) ≤ values from Nat.cast_le.2 (few v batch e)) le_rfl)
        let after (x : AtBatch × AtPart) : PMF (Shown I × (simulator.State × List AtPart)) :=
          (simulator.batch s.1 batch.mode batch.corrupted x.1).bind fun made =>
            PMF.pure ((batch.mode, made.1, batch.corrupted.zipIdx.map fun member => (member.1, made.2.1 member.2)), made.2.2, s.2 ++ [x.2])
        have same (w) : (simulator.world (leak w) count).batch s batch = (leak w batch).bind after := rfl
        let go (w) (a : Shown I × (simulator.State × List AtPart)) := World.steps (simulator.world (leak w) count) scheduler (next a.1) n { v with batches := v.batches ++ [a.1] } a.2
        have main := sum_bind_few (told batch) (fun w => leak w batch) (tells v batch e) (fun w x => (after x).bind (go w)) (fun w => {v | guess v = w}) _
          fun x => sum_bind_le (after x) go _ _ fun a => ih a.1 n _ a.2
        refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) main
        rw [← PMF.bind_bind, ← same]; rfl

/-- **What scores and verdicts can tell of a secret.** A service is zero knowledge up to a leak that takes at most so many values a batch. Then a party that sees a whole run, and names one of finitely many secrets,
has chances that sum, over the secrets, to at most values ^ batches plus the error of zero knowledge for each secret. So its mean chance is at most values ^ batches / the number of secrets, plus the error, which says something only if there are more secrets than that. One run serves all secrets: the requests, replies and forming of batches are the same for all, so what they tell is not counted. -/
theorem guesses_le (service : W → Service I) {limits : Limits I.Mode} {error : ℝ≥0∞} (hides : ∀ secret, ZeroKnowledgeBy simulator (service secret) (leak secret) limits error)
    (run : Run I limits) (some : 1 ≤ values) (few : ∀ view, ∀ batch ∈ run.scheduler view, (told batch).card ≤ values)
    (tells : ∀ view, ∀ batch ∈ run.scheduler view, ∀ secret, (leak secret batch).support ⊆ told batch) (guess : ServiceView I → W) :
    ∑ secret, Prob ((service secret).world.experiment run.scheduler run.adversary run.batchCount) {view | guess view = secret} ≤ values ^ run.batchCount + Fintype.card W * error := by
  let ideal (w : W) := (simulator.world (leak w) run.batchCount).experiment run.scheduler run.adversary run.batchCount
  have close (w) : Prob ((service w).world.experiment run.scheduler run.adversary run.batchCount) {view | guess view = w} ≤ (ideal w).toOuterMeasure {view | guess view = w} + error := by
    have := (le_iSup (fun event : Set (ServiceView I) => max (Prob ((service w).world.experiment run.scheduler run.adversary run.batchCount) event - eventProbability (ideal w) event)
      (eventProbability (ideal w) event - Prob ((service w).world.experiment run.scheduler run.adversary run.batchCount) event)) {view | guess view = w}).trans (hides w run).1
    exact tsub_le_iff_left.1 ((le_max_left _ _).trans this)
  refine (Finset.sum_le_sum fun w _ => close w).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  refine add_le_add_left ?_ _
  let start : PMF (Commitment × I.Published × (simulator.State × List AtPart)) := (simulator.start run.batchCount).map fun started => (started.1, started.2.1, started.2.2, [])
  let go (w : W) (a : Commitment × I.Published × (simulator.State × List AtPart)) : PMF (ServiceView I) :=
    World.steps (simulator.world (leak w) run.batchCount) run.scheduler (run.adversary a.1 a.2.1) run.batchCount { commitment := a.1, published := a.2.1 } a.2.2
  have same (w) : ideal w = start.bind (go w) := by
    show World.experiment _ _ _ _ = _
    unfold World.experiment
    rfl
  simp only [same]
  exact sum_bind_le start go _ _ fun a => guesses_steps simulator leak told some _ _ few tells _ _ _ _ _
end VerifiableInference
