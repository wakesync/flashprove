-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkKit.lean: three general lemmas for arguments whose verifier takes links: completeness from every run, binding from soundness, privacy under a map of proofs.
After KL/SharedBatchBridge (complete, binds), made general in the argument. -/
import KL.SharedBatchBridge

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open CommitAndProve

namespace VerifiableInference.WithLinks
variable {Ix X W PP IVK ISK Pf Pf' : Type}

theorem complete {R : IndexedRelation Ix X W PP} {A : Argument 256 Ix X W IVK ISK Pf}
    (passes : ∀ i x w, R.rel i x w → ∀ h, ∀ key ∈ ((A.C i).run h).support, ∀ π ∈ ((A.P key.2 x w).run h).support, (A.V key.1 x π).run h = PMF.pure true) : HasCompletenessError R A 0 := by
  intro i x w related
  have zero (h : Oracle 256) : prob ((completenessExp A i x w).run h) {b | b = false} = 0 := by
    simp only [completenessExp, sessionExp, CommitAndProve.run_bind, bind]
    unfold prob
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro b mem no
    simp only [PMF.mem_support_bind_iff] at mem
    obtain ⟨key, m, π, made, said⟩ := mem
    rw [passes i x w related h key m π made, PMF.support_pure] at said
    exact Bool.noConfusion (said.symm.trans no)
  unfold Pr PrCoins
  exact le_of_eq ((MeasureTheory.lintegral_congr zero).trans MeasureTheory.lintegral_zero)

theorem binds {system : ArgumentSystem} {claim : system.Weights → List Token → List Token → Prop} {R : IndexedRelation system.Weights X W PP} {A : Argument 256 system.Weights X W Commitment ISK system.Proof}
    (text : X → List Token × List Token) (enters : X → Prop) {extractor : Commitment → QueryLog → Option system.Weights} {filler : X → W} {ε : ℕ → ℝ≥0∞}
    (check : ∀ c x π h, (A.V c x π).run h = PMF.pure (decide (enters x) && (system.verify c (text x).1 (text x).2 π).evaluate h))
    (filled : ∀ w x, claim w (text x).1 (text x).2 → enters x → R.rel w x (filler x)) (sound : SoundForWith system extractor claim ε) :
    HasIndexBindingWith R A ⟨extractor, fun _ _ x _ _ => filler x⟩ fun a b => ε (a + b) := by
  intro tC tP St Ct Pt hC hP
  have b1 := sound tC tP St (RandomizedOracleAlgorithm.ofCommitAndProve Ct)
    ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve Ct tC).mpr hC)
    (fun state => (RandomizedOracleAlgorithm.ofCommitAndProve (Pt state)).bind fun xp => .done ((text xp.1).1, (text xp.1).2, xp.2))
    (fun state => queryBound_map _ (RandomizedOracleAlgorithm.ofCommitAndProve (Pt state)) tP
        ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve (Pt state) tP).mpr (hP state)))
  refine le_trans ?_ b1
  unfold Prob Pr PrCoins
  refine MeasureTheory.lintegral_mono fun H => ?_
  simp only [bindingExp, check,
      CommitAndProve.run_bind, bind, pure, VerifiableInference.run_bind, run_done, DeterministicOracleAlgorithm.run_asExperimentStep,
      PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, OracleAlgorithm.run, eventProbability_eq]
  rw [prob_bind, prob_bind]
  refine expect_mono _ fun c => ?_
  have hlog := run_withQueryLog_bind_fst H (RandomizedOracleAlgorithm.ofCommitAndProve (Pt c.1.2))
    (fun xp => PMF.pure (⟨decide (enters xp.1) && (system.verify c.1.1 (text xp.1).1 (text xp.1).2 xp.2).evaluate H,
      extractor c.1.1 c.2, xp.1, filler xp.1⟩ : BindingOutcome system.Weights X W))
  rw [RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog] at hlog
  rw [hlog, prob_bind, prob_bind]
  refine expect_mono _ fun p => ?_
  rw [prob_pure, prob_pure]
  refine ind_le ?_
  rintro ⟨accepted, bad⟩
  obtain ⟨entered, accepted⟩ := Bool.and_eq_true_iff.1 accepted
  refine ⟨accepted, ?_⟩
  rintro ⟨w, found, related⟩
  change p.1 ∉ R.L (extractor c.1.1 c.2) ∨ ¬ R.rel' (extractor c.1.1 c.2) p.1 (filler p.1) at bad
  change extractor c.1.1 c.2 = some w at found
  rw [found] at bad
  have good : R.rel w p.1 (filler p.1) := filled w _ related (of_decide_eq_true entered)
  exact bad.elim (fun no => no ⟨_, good⟩) fun no => no good

/-! ## A map of proofs -/
variable (g : Pf → Pf')
/-- The simulator whose proofs go through a map. -/
def mapped (S : CommitAndProve.Simulator 256 PP IVK X Pf) : CommitAndProve.Simulator 256 PP IVK X Pf' := ⟨S.St, S.init, S.answer, fun s x => (S.prove s x).map (Prod.map g id)⟩
def back : AdvVerifier 256 X Pf' → AdvVerifier 256 X Pf
  | .halt => .halt
  | .query q k => .query q fun r => back (k r)
  | .sample n k => .sample n fun r => back (k r)
  | .request k => .request fun x π => back (k x (g π))
def onView (v : CommitAndProve.View 256 IVK X Pf) : CommitAndProve.View 256 IVK X Pf' := ⟨v.ivk, v.sessions.map (Prod.map id g), v.trace, v.coins⟩
theorem back_bound : ∀ (V : AdvVerifier 256 X Pf') (t : ℕ), V.QueryBound t → (back g V).QueryBound t
  | .halt, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ k, t + 1, h => fun r => back_bound (k r) t (h r)
  | .sample _ k, t, h => by cases t <;> exact fun r => back_bound (k r) _ (h r)
  | .request k, t, h => by cases t <;> exact fun x π => back_bound (k x (g π)) _ (h x _)
variable {g} {R : IndexedRelation Ix X W PP} {A : Argument 256 Ix X W IVK ISK Pf} {B : Argument 256 Ix X W IVK ISK Pf'} {S : CommitAndProve.Simulator 256 PP IVK X Pf} (Z : ViewEnv 256 IVK X W Pf')
theorem mapped_real {h} (proves : ∀ s x w, (B.P s x w).run h = ((A.P s x w).run h).map g) (isk) : ∀ (V : AdvVerifier 256 X Pf') n v,
    (realLoop B Z isk V n (onView g v)).run h = ((realLoop A (Z ∘ onView g) isk (back g V) n v).run h).map (onView g)
  | .halt, _, _ => by rw [back, realLoop, realLoop]; exact (PMF.pure_map _ _).symm
  | .query q k, n, v => by rw [back, realLoop, realLoop]; exact mapped_real proves isk (k _) n { v with trace := v.trace ++ [(q, h q)] }
  | .sample m k, n, v => by
    rw [back, realLoop, realLoop]
    exact (congrArg _ (funext fun r => mapped_real proves isk (k r) n { v with coins := v.coins ++ [r.val] })).trans (PMF.map_bind ..).symm
  | .request _, 0, _ => by rw [back, realLoop, realLoop]; exact (PMF.pure_map _ _).symm
  | .request k, n + 1, v => by
    rw [back, realLoop, realLoop, Function.comp]
    cases Z (onView g v) with
    | none => exact (PMF.pure_map _ _).symm
    | some xw =>
      dsimp only
      rw [CommitAndProve.run_bind, CommitAndProve.run_bind, proves, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun π => Eq.trans ?_ (mapped_real proves isk (k xw.1 (g π)) n _))
      simp [onView]
theorem mapped_ideal : ∀ (V : AdvVerifier 256 X Pf') n v (s : S.St),
    idealLoop (mapped g S) Z V n (onView g v) s = (idealLoop S (Z ∘ onView g) (back g V) n v s).map (onView g)
  | .halt, _, _, _ => by rw [back, idealLoop, idealLoop]; exact (PMF.pure_map _ _).symm
  | .query q k, n, v, s => by
    rw [back, idealLoop, idealLoop, PMF.map_bind]
    exact congrArg _ (funext fun out => mapped_ideal (k _) n { v with trace := v.trace ++ [(q, out.1)] } out.2)
  | .sample m k, n, v, s => by
    rw [back, idealLoop, idealLoop, PMF.map_bind]
    exact congrArg _ (funext fun r => mapped_ideal (k r) n { v with coins := v.coins ++ [r.val] } s)
  | .request _, 0, _, _ => by rw [back, idealLoop, idealLoop]; exact (PMF.pure_map _ _).symm
  | .request k, n + 1, v, s => by
    rw [back, idealLoop, idealLoop, Function.comp]
    cases Z (onView g v) with
    | none => exact (PMF.pure_map _ _).symm
    | some xw =>
      dsimp only
      rw [PMF.map_bind]
      refine (PMF.bind_map ..).trans (congrArg _ (funext fun out => Eq.trans ?_ (mapped_ideal (k xw.1 (g out.1)) n _ out.2)))
      simp [onView]
/-- **Privacy doesn't read V, and it passes through a map of the proofs.** -/
theorem private_mapped (commits : ∀ i h, (B.C i).run h = (A.C i).run h) (proves : ∀ h s x w, (B.P s x w).run h = ((A.P s x w).run h).map g) {ζ} (z : HasStrongIndexPrivacyWith R A S ζ) :
    HasStrongIndexPrivacyWith R B (mapped g S) ζ := fun i Z valid q V n few => by
  obtain ⟨a, b⟩ := z i (Z ∘ onView g) (fun v => valid _) q (fun c => back g (V c)) n fun c => back_bound g _ _ (few c)
  have real (h) : (realExp B V Z i n).run h = ((realExp A (fun c => back g (V c)) (Z ∘ onView g) i n).run h).map (onView g) := by
    simp only [realExp, CommitAndProve.bind_eq, CommitAndProve.run_bind, commits, PMF.map_bind]
    exact congrArg _ (funext fun key => mapped_real Z (proves h) key.2 (V key.1) n ⟨key.1, [], [], []⟩)
  have ideal : idealExp R (mapped g S) V Z i n = (idealExp R S (fun c => back g (V c)) (Z ∘ onView g) i n).map (onView g) := by
    rw [idealExp, idealExp, PMF.map_bind]
    exact congrArg _ (funext fun out => mapped_ideal (g := g) (S := S) Z (V out.1) n ⟨out.1, [], [], []⟩ out.2)
  refine ⟨iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ (onView g ⁻¹' E)).trans a), ?_⟩
  · simp only [Pr, PrCoins, prob, real, ideal, PMF.toOuterMeasure_map_apply]
  · rw [ideal, prob, PMF.toOuterMeasure_map_apply]; exact b
end VerifiableInference.WithLinks
