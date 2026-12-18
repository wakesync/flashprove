-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublishedKit.lean: general steps from a commit-and-prove argument to the statements of FlashProve 0.16.0. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.CardsThinHide
import AsPublished.Bridge.Iff
noncomputable section
namespace KL.Published
open VerifiableInference AtEveryRequest FlashProve.Compiler
open CommitAndProve (AdvVerifier idealLoop realLoop)
open scoped ENNReal

/-! ## Zero knowledge at every request, from index privacy -/

abbrev View := VerifiableInference.View
section
variable {P Q : Type} (C : View P → Option Request) (told : Request → Outcome) (empty : P) (words : List Token)
abbrev Inside (P : Type) := CommitAndProve.View 256 Commitment Request P
/-- The verifier that answers refused requests itself. -/
def inner : MaliciousVerifier P → ℕ → View P → AdvVerifier 256 Request P
  | .stop, _, _ => .halt
  | .query x k, n, o => .query x fun d => inner (k d) n { o with queryLog := o.queryLog ++ [(x, d)] }
  | .sample b k, n, o => .sample b fun d => inner (k d) n { o with randomSamples := o.randomSamples ++ [d.val] }
  | .requestProof _, 0, _ => .halt
  | .requestProof k, n + 1, o => (C o).elim .halt fun r => if told r = .served then .request fun _ π => inner (k r π) n { o with proofs := o.proofs ++ [(r, π)] }
      else inner (k r empty) n { o with proofs := o.proofs ++ [(r, empty)] }
/-- The view of the given verifier, from proofs, answers and draws. -/
def replay : MaliciousVerifier P → ℕ → View P → List (Request × P) → QueryLog → List ℕ → View P
  | .stop, _, o, _, _, _ => o
  | .query x k, n, o, ps, qs, rs => qs.head?.elim o fun a => replay (k a.2) n { o with queryLog := o.queryLog ++ [(x, a.2)] } ps qs.tail rs
  | .sample b k, n, o, ps, qs, rs => rs.head?.elim o fun a => replay (k (.ofNat (b + 1) a)) n { o with randomSamples := o.randomSamples ++ [a] } ps qs rs.tail
  | .requestProof _, 0, o, _, _, _ => o
  | .requestProof k, n + 1, o, ps, qs, rs => (C o).elim o fun r => if told r = .served then ps.head?.elim o fun a => replay (k r a.2) n { o with proofs := o.proofs ++ [(r, a.2)] } ps.tail qs rs
      else replay (k r empty) n { o with proofs := o.proofs ++ [(r, empty)] } ps qs rs
theorem inner_bound : ∀ (V : MaliciousVerifier P) n o q, V.QueryBound q → (inner C told empty V n o).QueryBound q
  | .stop, _, _, _, _ => trivial
  | .query .., _, _, 0, h => h
  | .query _ k, _, _, _ + 1, h => fun d => inner_bound (k d) _ _ _ (h d)
  | .sample _ k, _, _, _, h => fun d => inner_bound (k d) _ _ _ (h d)
  | .requestProof _, 0, _, _, _ => trivial
  | .requestProof k, _ + 1, o, _, h => by
    rw [inner]; cases C o with
    | none => trivial
    | some r => rw [Option.elim_some]; split; exacts [fun _ π => inner_bound (k r π) _ _ _ (h ..), inner_bound (k r _) _ _ _ (h ..)]
/-- The simulator that is told one bit: it runs the given one on a served request. -/
def oneBit (S : CommitAndProve.Simulator 256 Q Commitment Request P) : SimulatorWithLeakage Q Outcome P :=
  ⟨S.St, S.init, S.answer, fun s r bit => if bit = .served then S.prove s (words ++ r.1, r.2) else PMF.pure (empty, s)⟩
variable (G : Inside P → View P)
def outer (i : Inside P) : View P := { G i with queryLog := i.trace }
def picks : CommitAndProve.ViewEnv 256 Commitment Request Unit P := fun i => ((C (outer G i)).filter (told · = .served)).map fun r => ((words ++ r.1, r.2), ())
theorem steps (S : CommitAndProve.Simulator 256 Q Commitment Request P) (V : MaliciousVerifier P) : ∀ n m o (i : Inside P) (s : S.St), n ≤ m → o.queryLog = i.trace →
    (∀ ps qs rs, G ⟨i.ivk, i.sessions ++ ps, i.trace ++ qs, i.coins ++ rs⟩ = replay C told empty V n o ps qs rs) →
    AtEveryRequest.simulatedSteps (oneBit empty words S) told C V n o s = (idealLoop S (picks C told words G) (inner C told empty V n o) m i s).map (outer G) := by
  have here {o : View P} {i : Inside P} (log : o.queryLog = i.trace) (e : G ⟨i.ivk, i.sessions ++ [], i.trace ++ [], i.coins ++ []⟩ = o) : outer G i = o := by
    simp only [List.append_nil] at e; rw [outer, show G i = o from e, ← log]
  induction V with
  | «stop» => intro n m o i s _ log e; rw [inner, idealLoop, PMF.pure_map, here log (e ..)]; rfl
  | query x k ih =>
    intro n m o i s le log e; rw [inner, idealLoop, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun a => ih a.1 _ _ _ _ _ le (congrArg (· ++ _) log) fun ps qs rs => by simpa [replay] using e ps ((x, a.1) :: qs) rs)
  | sample b k ih =>
    intro n m o i s le log e; rw [inner, idealLoop, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun a => ih a _ _ _ _ _ le log fun ps qs rs => by simpa [replay] using e ps qs (a.val :: rs))
  | requestProof k ih =>
    rintro (_ | n) m o i s le log e
    · rw [inner, idealLoop, PMF.pure_map, here log (e ..)]; rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) (by omega)
    rw [inner, AtEveryRequest.simulatedSteps]; simp only [replay] at e
    cases c : C o with
    | none => rw [c] at e; rw [Option.elim_none, idealLoop, PMF.pure_map, here log (e ..)]
    | some r =>
      simp only [c, Option.elim_some] at e ⊢
      by_cases y : told r = .served
      · simp only [if_pos y] at e ⊢
        have z : picks C told words G i = some ((words ++ r.1, r.2), ()) := by simp [picks, here log (e ..), c, y]
        rw [idealLoop, z]; simp only [oneBit, if_pos y, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun a => ih r a.1 _ _ _ _ _ (by omega) log fun ps qs rs => by simpa using e (((words ++ r.1, r.2), a.1) :: ps) qs rs)
      · simp only [if_neg y] at e ⊢
        simp only [oneBit, if_neg y, PMF.pure_bind]
        exact ih r _ _ _ _ _ _ (by omega) log e
end

variable {A : ArgumentSystem} {words : List Token} {model : A.Weights → List Token → Option Token} {empty : A.Proof}
/-- The honest side at one hash function, in a simulator's form. -/
def honestAt (A : ArgumentSystem) (h : Hash) (w : A.Weights) : CommitAndProve.Simulator 256 Unit Commitment Request A.Proof :=
  ⟨A.CommitmentRandomness, fun _ _ => (A.sampleCommitmentRandomness.run h).map fun r => ((A.commit w r).evaluate h, r), fun r x => PMF.pure (h x, r), fun r x => ((A.prove w r x.1 x.2).run h).map (·, r)⟩
theorem loop_honest (h w r Z) (V : AdvVerifier 256 Request A.Proof) : ∀ n i, (realLoop A.asArgument Z (w, r) V n i).run h = idealLoop (honestAt A h w) Z V n i r := by
  induction V with
  | halt => intro _ _; rfl
  | query x k ih => intro n i; rw [idealLoop]; exact (ih ..).trans (PMF.pure_bind (h x, r) fun out => idealLoop (honestAt A h w) Z (k out.1) n { i with trace := i.trace ++ [(x, out.1)] } out.2).symm
  | sample b k ih => intro n i; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  | request k ih =>
    rintro (_ | n) i; · rfl
    rw [realLoop, idealLoop]; cases Z i with
    | none => rfl
    | some x => simp only [CommitAndProve.run_bind, ih]; simp only [honestAt, PMF.bind_map, ArgumentSystem.asArgument, RandomizedOracleAlgorithm.run_toCommitAndProve]; rfl
theorem steps_honest (h w r C) {told : Request → Outcome} (refuses : ∀ x, told x ≠ .served → (A.prove w r (words ++ x.1) x.2).run h = PMF.pure empty) (V : MaliciousVerifier A.Proof) :
    ∀ n o, (realSteps (behind A words model) C w r V n o).run h = AtEveryRequest.simulatedSteps (oneBit empty words (honestAt A h w)) told C V n o r := by
  induction V with
  | «stop» => intro _ _; rfl
  | query x k ih =>
    intro n o; rw [AtEveryRequest.simulatedSteps]
    exact (ih ..).trans (PMF.pure_bind (h x, r) fun out => AtEveryRequest.simulatedSteps (oneBit empty words (honestAt A h w)) told C (k out.1) n { o with queryLog := o.queryLog ++ [(x, out.1)] } out.2).symm
  | sample b k ih => intro n i; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  | requestProof k ih =>
    rintro (_ | n) o; · rfl
    rw [realSteps, AtEveryRequest.simulatedSteps]; cases C o with
    | none => rfl
    | some x =>
      simp only [through_run_bind, ih]
      by_cases y : told x = .served
      · simp only [oneBit, if_pos y, honestAt, PMF.bind_map]; rfl
      · simp only [oneBit, if_neg y, refuses x y, PMF.pure_bind]
theorem everyRequest {claim S ζ} {told : A.Weights → Request → Outcome} (hides : CommitAndProve.HasStrongIndexPrivacyWith (A.asRelation claim) A.asArgument S ζ)
    (serves : ∀ w x, told w x = .served → claim w (words ++ x.1) x.2) (refuses : ∀ w r h x, told w x ≠ .served → (A.prove w r (words ++ x.1) x.2).run h = PMF.pure empty) :
    ZeroKnowledgeWhereBy (behind A words model) (oneBit empty words S) (fun _ => True) told ζ := by
  intro w C _ q V n few
  let G (i : Inside A.Proof) := replay C (told w) empty (V i.ivk) n ⟨i.ivk, [], [], []⟩ i.sessions i.trace i.coins
  obtain ⟨near, same⟩ := hides w (picks C (told w) words G) (fun i x _ e => by
    obtain ⟨r, m, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact serves w r (of_decide_eq_true (Option.filter_eq_some_iff.1 m).2)) q (fun c => inner C (told w) empty (V c) n ⟨c, [], [], []⟩) n fun c => inner_bound _ _ _ _ _ _ _ (few c)
  have ideal : AtEveryRequest.simulatedExperiment (behind A words model) (oneBit empty words S) told V C w n = (CommitAndProve.idealExp (A.asRelation claim) S (fun c => inner C (told w) empty (V c) n ⟨c, [], [], []⟩) (picks C (told w) words G) w n).map (outer G) :=
    (congrArg (PMF.bind _) (funext fun a : Commitment × S.St => steps C (told w) empty words G S (V a.1) n n _ ⟨a.1, [], [], []⟩ a.2 le_rfl rfl fun _ _ _ => rfl)).trans (PMF.map_bind ..).symm
  have real (E) : Prob (realExperiment (behind A words model) V C w n) E =
      CommitAndProve.Pr (CommitAndProve.realExp A.asArgument (fun c => inner C (told w) empty (V c) n ⟨c, [], [], []⟩) (picks C (told w) words G) w n) fun _ => outer G ⁻¹' E := by
    refine MeasureTheory.lintegral_congr fun h => .trans (congrArg (eventProbability · E) ?_) (eventProbability_map ..)
    simp only [realExperiment, CommitAndProve.realExp, CommitAndProve.run_bind, bind, through_run_bind, through_run_step, PMF.pure_bind, PMF.map_bind]
    simp only [ArgumentSystem.asArgument, RandomizedOracleAlgorithm.run_toCommitAndProve, bind, through_run_bind, through_run_step, PMF.pure_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => (steps_honest (A := A) h w r C (refuses w r h) ..).trans ((steps C (told w) empty words G (honestAt A h w) _ n n _ ⟨_, [], [], []⟩ r le_rfl rfl fun _ _ _ => rfl).trans ?_))
    rw [← loop_honest]; simp only [pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
  rw [ideal]
  refine ⟨iSup_le fun E => ?_, (eventProbability_map ..).trans same⟩
  rw [real, eventProbability_map]; exact (le_iSup _ (outer G ⁻¹' E)).trans near
/-- Where the bit can be read off the request, nothing need be told. -/
def guessing {Q P T : Type} (S : SimulatorWithLeakage Q T P) (guess : Request → T) : Simulator Q P := ⟨S.State, S.start, S.answerQuery, fun s r => S.simulateProof s r (guess r)⟩
theorem untold {T : Type} {S : SimulatorWithLeakage A.PublicParameters T A.Proof} {told ζ guess domain} (hides : ZeroKnowledgeWhereBy A S (fun _ => True) told ζ)
    (right : ∀ w p o, domain w p o → A.IsModelOutput w p o → told w (p, o) = guess (p, o)) : ZeroKnowledgeOnBy A (guessing S guess) domain ζ := by
  intro w C ok q V n few
  have same (V : MaliciousVerifier A.Proof) : ∀ n o s, VerifiableInference.simulatedSteps (guessing S guess) C V n o s = AtEveryRequest.simulatedSteps S (told w) C V n o s := by
    induction V with
    | «stop» => intro _ _ _; rfl
    | query _ _ ih | sample _ _ ih => intro _ _ _; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
    | requestProof k ih =>
      rintro (_ | n) o s; · rfl
      rw [VerifiableInference.simulatedSteps, AtEveryRequest.simulatedSteps]; cases c : C o with
      | none => rfl
      | some x => simp only [right w x.1 x.2 (ok _ _ _ c).1 (ok _ _ _ c).2]; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  rw [show VerifiableInference.simulatedExperiment A (guessing S guess) V C w n = AtEveryRequest.simulatedExperiment A S told V C w n from congrArg (PMF.bind _) (funext fun _ => same ..)]
  exact hides w C (fun _ _ _ => trivial) q V n few

/-! ## Refusals, budgets, numbers -/

theorem one_le_of_rejected {domain α w p o} (complete : CompleteOn A domain α) (member : domain w p o) (own : A.IsModelOutput w p o)
    (no : ∀ h c r, ∀ π ∈ ((A.prove w r p o).run h).support, A.accepts h c p o π = false) : 1 ≤ α := by
  refine le_of_eq_of_le ?_ (complete w p o member own)
  refine Proof.oracle_univ.symm.trans (MeasureTheory.lintegral_one.symm.trans (MeasureTheory.lintegral_congr fun h => ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun answer m => ?_).symm))
  simp only [bind, through_run_bind, through_run_step, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨r, -, π, m, rfl⟩ := m
  exact no h _ r π m
theorem sound_le_binding (q) : finalSoundnessError q ≤ finalBindingError q := by
  refine le_trans ?_ (le_max_left ..); unfold finalSoundnessError soundnessErrorInQueries; gcongr <;> decide
set_option exponentiation.threshold 300 in
theorem error_le (q : ℕ) (small : finalSoundnessError q < 1) : Cards.Thin.narrow q 1 + stringError ≤ finalSoundnessError q := by
  unfold Cards.Thin.narrow stringError setupError collisionError finalSoundnessError soundnessErrorInQueries errorFactorPerQuery verifierQueryAllowance at *
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)] at small
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] at *
  push_cast at *
  have a : (0 : ℝ) ≤ q := q.cast_nonneg
  have b : (0 : ℝ) ≤ (q + 1 + 8388608 + 2) ^ 2 / 2 ^ 256 := by positivity
  have c : (q : ℝ) * q ≤ q * 2 ^ 124 := mul_le_mul_of_nonneg_left (by linarith) a
  linarith
set_option exponentiation.threshold 300 in
theorem binding_small {q} (few : q ≤ 2 ^ 95) : finalBindingError q < 1 / 2 := by
  unfold finalBindingError soundnessErrorInQueries bindingErrorInQueries errorFactorPerQuery verifierQueryAllowance honestQueryBudget
  grw [few]
  refine max_lt ?_ ?_ <;> rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] <;> norm_num [ENNReal.toReal_div]
set_option exponentiation.threshold 600 in
theorem leak_published {q : ℕ} (asked : q ≤ 2 ^ 64) : closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 48) 1000 q + 1 / 2 ^ 250 ≤ finalZeroKnowledgeError ∧ closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 51) 900 q + 1 / 2 ^ 250 ≤ finalZeroKnowledgeError := by
  constructor
  all_goals
  grw [closedError_mono le_rfl le_rfl asked]
  simp only [closedError, finalZeroKnowledgeError]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
/-- Two outputs of one length that are always accepted. -/
theorem half_le {ε n w p a b} (sound : Sound A ε) (within : WithinBudget A n) (ne : a ≠ b) (x : Proof.Yes A w p [a]) (y : Proof.Yes A w p [b]) : 1 / 2 ≤ ε n := by
  have := Proof.soundnessError_ge ((sound_iff_soundFor A ε).1 sound) within w p (fun _ _ => id) {[a], [b]} 1 (by simp) (by simp [x, y])
  rw [Finset.card_pair (by simpa using ne), Nat.cast_ofNat, ← one_add_one_eq_two, ENNReal.add_le_add_iff_right (by simp), one_add_one_eq_two] at this
  exact (ENNReal.div_le_iff' (by simp) (by simp)).2 this
theorem half_le_behind {ε n w p q a b} (sound : FlashProve0160.Sound (FlashProve0160.Bridge.toPublished (behind A words model)) ε) (within : WithinBudget (behind A words model) n) (ne : a ≠ b)
    (e : words ++ p = q) (x : Proof.Yes A w q [a]) (y : Proof.Yes A w q [b]) : 1 / 2 ≤ ε n := by
  subst e; exact half_le ((FlashProve0160.Bridge.sound_iff ..).2 sound) within ne x y
theorem verify_true {W S V : Type} {X : Protocol W S V} {h c p o f} (yes : (X.verify c p o f).evaluate h = true) :
    (X.files f).client ≠ [] ∧ ∃ outcome slot masks reply, X.holds false outcome slot masks reply p o := by
  simp only [Protocol.verify, evaluate_bind, evaluate_pure, Option.isSome_iff_exists] at yes
  obtain ⟨_, run⟩ := yes
  replace run := Check.does_of_at run
  rw [checkClient_split, Check.does_bind] at run
  obtain ⟨⟨root, outcome⟩, _, _, -, run, -⟩ := run
  rw [Protocol.clientRest, Reading.does_whole, Reading.read_bind] at run
  obtain ⟨form, _, one, e, run⟩ := run
  refine ⟨by rw [e]; cases form <;> simp_all, ?_⟩
  iterate 4 rw [Reading.read_bind] at run; obtain ⟨_, _, -, -, run⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨⟨reply, mask⟩, _, _, _, -, run, -⟩ := run
  simp only [] at run
  iterate 2 rw [Reading.lift_bind] at run; obtain ⟨_, run, -⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, _, _, -, run, -⟩ := run
  exact ⟨_, _, _, _, (Reading.does_guard.1 run).1⟩
end KL.Published
