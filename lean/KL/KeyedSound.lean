-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSound.lean: the game of a cheating provider in the names of the statements, the cut checks against the full ones, and that a commitment opens to one secret, from statements 1 and 3. -/
import KL.KeyedCut
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
variable {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞} {next sample prove}
namespace Proof.Sound
open CommitAndProve (OracleAlgorithm Trace prob PrCoins Pr)
variable {C St Answer : Type}
/-- The two stages of a cheating provider at a hash function: the committer's output with its trace, and the answer. -/
def stages (hash : Hash) (committer : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer) : PMF (((C × St) × QueryLog) × Answer) :=
  (committer.withTrace.run hash).bind fun c => ((prover c.1).run hash).bind fun a => PMF.pure (c, a)
theorem prob_stages {O : Type} (hash : Hash) (committer : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer) (out : (C × St) × QueryLog → Answer → O) (E : Set O) :
    prob ((committer.withTrace.run hash).bind fun c => ((prover c.1).run hash).bind fun a => PMF.pure (out c a)) E = prob (stages hash committer prover) {z | out z.1 z.2 ∈ E} := by
  simp only [stages, CommitAndProve.prob_bind, CommitAndProve.prob_pure, Set.mem_setOf_eq]
/-- The committer in the names of the statements. It hands its whole output to the prover. -/
def committerOf {K : Type} (name : C × St → K) (committer : OracleAlgorithm 256 (C × St)) : RandomizedOracleAlgorithm (K × C × St) :=
  (RandomizedOracleAlgorithm.ofCommitAndProve committer).bind fun c => .done (name c, c)
def proverOf {B : Type} (answer : C × St → Answer → B) (prover : C × St → OracleAlgorithm 256 Answer) (c : C × St) : RandomizedOracleAlgorithm B :=
  (RandomizedOracleAlgorithm.ofCommitAndProve (prover c)).bind fun a => .done (answer c a)
theorem committerOf_bound {K : Type} (name : C × St → K) {committer : OracleAlgorithm 256 (C × St)} {t} (b : committer.QueryBound t) : (committerOf name committer).QueryBound t :=
  queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).2 b)
theorem proverOf_bound {B : Type} (answer : C × St → Answer → B) {prover : C × St → OracleAlgorithm 256 Answer} {t} (b : ∀ c, (prover c).QueryBound t) (c) : (proverOf answer prover c).QueryBound t :=
  queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve _ _).2 (b c))
theorem run_renamed {K B O : Type} (hash : Hash) (name : C × St → K) (answer : C × St → Answer → B) (committer : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer)
    (out : K → QueryLog → B → O) (E : Set O) :
    eventProbability (((committerOf name committer).withQueryLog.run hash).bind fun c => ((proverOf answer prover c.1.2).run hash).bind fun b => PMF.pure (out c.1.1 c.2 b)) E =
      prob (stages hash committer prover) {z | out (name z.1.1) z.1.2 (answer z.1.1 z.2) ∈ E} := by
  rw [← prob_stages hash committer prover (fun c a => out (name c.1) c.2 (answer c.1 a))]
  have p : ∀ c, (proverOf answer prover c).run hash = ((prover c).run hash).bind fun a => PMF.pure (answer c a) := fun c => by
    rw [proverOf, through_run_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve]; rfl
  simp only [p, committerOf, run_withQueryLog_map, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog, eventProbability_eq]
/-- The experiment of CheatsAtMost, where the indexer and the judge draw no coins. -/
theorem run_cheats {Key Model Safeguards Request : Type} {A : Argument 256 Key Model Safeguards Request} {keys : A.Keys} (index : A.index = .pure (some keys)) (hash : Hash)
    (committer : A.Keys → OracleAlgorithm 256 (A.Commitment × A.Commitment × St)) (prover : St → OracleAlgorithm 256 Answer)
    {judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm 256 Bool} {tells : A.Commitment → A.Commitment → Answer → Bool} (judged : ∀ cm cm' x, (judge keys cm cm' x).run hash = PMF.pure (tells cm cm' x))
    (E : CommitAndProve.Preprocessing.Extractor A) (Wrong : Option Model → Option Safeguards → Answer → Prop) :
    PrCoins hash (A.withKeysAndTrace fun keys first => do
          let ((cm, cm', st), trace) ← (committer keys).withTrace
          let answer ← prover st
          let yes ← judge keys cm cm' answer
          pure (yes, E.model keys.1.1 cm (first ++ trace), E.safeguards keys.1.2 cm' (first ++ trace), answer)) {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2.1 o.2.2.2} =
      prob (stages hash (committer keys) fun c => prover c.2.2) {z | tells z.1.1.1 z.1.1.2.1 z.2 = true ∧ Wrong (E.model keys.1.1 z.1.1.1 z.1.2) (E.safeguards keys.1.2 z.1.1.2.1 z.1.2) z.2} := by
  have e := prob_stages hash (committer keys) (fun c => prover c.2.2) (fun c a => some (tells c.1.1 c.1.2.1 a, E.model keys.1.1 c.1.1 c.2, E.safeguards keys.1.2 c.1.2.1 c.2, a))
    {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2.1 o.2.2.2}
  simp only [Set.mem_setOf_eq, Option.mem_def, Option.some.injEq, exists_eq_left'] at e
  rw [← e]
  simp only [PrCoins, Argument.withKeysAndTrace, index, OracleAlgorithm.withTrace, List.nil_append, OracleAlgorithm.bind, CommitAndProve.bind_eq, CommitAndProve.pure_eq, CommitAndProve.run_bind, judged, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Option.mem_def]
theorem run_step {α : Type} (hash : Hash) (step : DeterministicOracleAlgorithm α) : (ruled step.asExperimentStep).run hash = PMF.pure (step.evaluate (HashRule.on endRule hash)) := by
  rw [ruled, RandomizedOracleAlgorithm.run_toCommitAndProve, run_underRule, through_run_step]
theorem run_decides (hash : Hash) (check : Check Unit) : (decides check).run hash = PMF.pure (Check.at (HashRule.on endRule hash) check).isSome := by
  rw [decides, run_step]; exact congrArg PMF.pure (through_evaluate_bind ..)
/-- An event on the two stages has at most this chance. -/
def Rare (committer : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer) (event : Hash → (C × St) × QueryLog → Answer → Prop) (δ : ℝ≥0∞) : Prop :=
  (Measurable fun hash => prob (stages hash committer prover) {z | event hash z.1 z.2}) ∧ ∫⁻ hash, prob (stages hash committer prover) {z | event hash z.1 z.2} ∂uniformRandomOracle ≤ δ
section
variable {committer : OracleAlgorithm 256 (C × St)} {prover : C × St → OracleAlgorithm 256 Answer} {a b : ℕ}
theorem Rare.of_prob {O : Type} {X : RandomizedOracleAlgorithm O} {E : Set O} {event δ} (small : Prob X E ≤ δ) (same : ∀ hash, eventProbability (X.run hash) E = prob (stages hash committer prover) {z | event hash z.1 z.2}) :
    Rare committer prover event δ := by
  unfold Rare; rw [← funext same]; exact ⟨measurable_eventProbability_run X E, small⟩
theorem Rare.sub {e δ} (r : Rare committer prover e δ) {event : Hash → Set (((C × St) × QueryLog) × Answer)} (sub : ∀ hash, ∀ z ∈ event hash, e hash z.1 z.2) :
    ∫⁻ hash, prob (stages hash committer prover) (event hash) ∂uniformRandomOracle ≤ δ :=
  le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono (stages hash committer prover) (F := {z | e hash z.1 z.2}) (sub hash)) r.2
variable (few : committer.QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
include few few'
theorem rare_of_binds {system : ArgumentSystem} {found ε} (binds : BindsWith system found ε) (name : C × St → Commitment) (answer : C × St → Answer → system.Weights × system.CommitmentRandomness) :
    Rare committer prover (fun hash c x => (system.commit (answer c.1 x).1 (answer c.1 x).2).evaluate hash = name c.1 ∧ found (name c.1) c.2 ≠ some (answer c.1 x).1) (ε (a + b)) := by
  refine .of_prob (binds a b _ _ (committerOf_bound name few) _ (proverOf_bound answer few')) fun hash => ?_
  simp only [bind, through_run_bind, through_run_step, pure, run_done, PMF.pure_bind]
  exact run_renamed hash name answer committer prover (fun c log x => (found c log, c, x.1, (system.commit x.1 x.2).evaluate hash)) _
end
section
variable {Key Model Safeguards Request : Type} {A : Argument 256 Key Model Safeguards Request} {keys : A.Keys} (index : A.index = .pure (some keys))
  {judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm 256 Bool} {tells : Hash → A.Commitment → A.Commitment → Answer → Bool} (judged : ∀ hash cm cm' x, (judge keys cm cm' x).run hash = PMF.pure (tells hash cm cm' x))
  {E : CommitAndProve.Preprocessing.Extractor A} {Wrong : Option Model → Option Safeguards → Answer → Prop} {ε : ℕ → ℕ → ℝ≥0∞}
include index judged
theorem cheats_of (small : ∀ (a b : ℕ) (St : Type) (committer : OracleAlgorithm 256 (A.Commitment × A.Commitment × St)) (prover : St → OracleAlgorithm 256 Answer),
    committer.QueryBound a → (∀ c, (prover c).QueryBound b) → ∫⁻ hash, prob (stages hash committer fun c => prover c.2.2)
      {z | tells hash z.1.1.1 z.1.1.2.1 z.2 = true ∧ Wrong (E.model keys.1.1 z.1.1.1 z.1.2) (E.safeguards keys.1.2 z.1.1.2.1 z.1.2) z.2} ∂uniformRandomOracle ≤ ε a b) : CheatsAtMost A E judge Wrong ε :=
  fun a b St committer prover few few' => le_trans (MeasureTheory.lintegral_mono fun hash => le_of_eq (run_cheats index hash committer prover (judged hash) E Wrong)) (small a b St _ _ (few keys) few')
end
end Proof.Sound
namespace Proof.Sound
open CommitAndProve (OracleAlgorithm)
variable (modes part Fits provider key) in
/-- The keys that the indexer gives. -/
def keys : (argument modes part Fits provider key).Keys := (((), ()), fun name => (key name, key name))
abbrev Link : Type := (Bytes × Bytes) × Bytes × Bytes
def checkLink (model safeguard : Sealed) (link : Link) : Check Unit := do
  checkOnce (modes.model.via modes.modelLink) modes.randomString 1 (model.1, link.1.1) link.2.1
  checkOnce (part.via modes.safeguardLink) modes.randomString 1 (safeguard.1, link.1.2) link.2.2
variable (modes part Fits) in
/-- What step 7 with links says, at the function behind the rule. -/
def lastStep (hash : Hash) (named : Mode × ℕ) (model safeguard : Sealed) : Option Request → Link ⊕ (Option Link × Keyed.Proof) → Bool
  | none, .inl link => (Check.at hash (checkLink (part := part) model safeguard link)).isSome
  | some request, .inr (none, proof) => (Check.at hash (checkRequest modes part Fits named.1 named.2 model safeguard request proof)).isSome
  | some request, .inr (some link, proof) => (Check.at hash (checkLink (part := part) model safeguard link)).isSome &&
      (Check.at hash (checkRequest modes part Fits named.1 named.2 (model.1, link.1.1) (safeguard.1, link.1.2) request proof)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (named : Mode × ℕ) (model safeguard : Sealed) : ∀ request proof,
    ((linking modes part Fits provider key).argument.verify (((), ()), named) model safeguard request proof).run hash = PMF.pure (lastStep modes part Fits (HashRule.on endRule hash) named model safeguard request proof)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ => rfl
  | some _, .inl _ => rfl
theorem run_acceptsAll {Model Safeguards Request : Type} {A : Argument 256 Key Model Safeguards Request} (hash : Hash) {keys : A.Keys} {cm cm' x a b c}
    (one : (A.verifyModel keys.1.1 cm x.2.1.1).run hash = PMF.pure a) (two : (A.verifySafeguards keys.1.2 cm' x.2.1.2).run hash = PMF.pure b)
    (three : (A.verify (keys.2 x.1).2 cm cm' x.2.2.1 x.2.2.2).run hash = PMF.pure c) : (A.acceptsAll keys cm cm' x).run hash = PMF.pure (a && b && c) := by
  simp only [Argument.acceptsAll, CommitAndProve.bind_eq, CommitAndProve.pure_eq, CommitAndProve.run_bind, one, two, three, PMF.pure_bind, OracleAlgorithm.run]
theorem isSome_unit {o : Option Unit} : o.isSome = true ↔ o = some () := by cases o <;> simp
/-- The link and proof of an answer. -/
def given : Link ⊕ (Option Link × Keyed.Proof) → Option Link × Keyed.Proof := Sum.elim (fun _ => (none, ⟨[], [], [], [], []⟩)) id
end Proof.Sound
theorem oneModel (binds : BindsWith ((compileAtAnyMode modes next sample prove).underRule endRule) model ε) : let A := argument modes part Fits provider key
    CheatsAtMost A (extractor modes part Fits provider key model safeguard) (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) fun a b => ε (a + b) := by
  refine Proof.Sound.cheats_of (keys := Proof.Sound.keys modes part Fits provider key) rfl (fun _ _ _ _ => Proof.Sound.run_step ..) fun a b St committer prover few few' => ?_
  refine (Proof.Sound.rare_of_binds few (fun c => few' c.2.2) binds (·.1.1) fun _ x => x).sub fun hash z bad => ⟨?_, bad.2⟩
  exact (evaluate_underRule ..).trans (of_decide_eq_true ((through_evaluate_bind ..).symm.trans bad.1))
theorem oneSafeguard (binds : Binds (fun secret randomness => (part.commit modes.randomString secret randomness).underRule endRule) safeguard ε) : let A := argument modes part Fits provider key
    CheatsAtMost A (extractor modes part Fits provider key model safeguard) (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => ε (a + b) := by
  refine Proof.Sound.cheats_of (keys := Proof.Sound.keys modes part Fits provider key) rfl (fun _ _ _ _ => Proof.Sound.run_step ..) fun a b St committer prover few few' => ?_
  refine (Proof.Sound.rare_of_binds few (fun c => few' c.2.2) (binds ((RandomizedOracleAlgorithm.ofCommitAndProve committer).bind fun c => (RandomizedOracleAlgorithm.ofCommitAndProve (prover c.2.2)).bind (.done ·.2)))
    (·.2.1.1) fun _ x => x).sub fun hash z bad => ⟨?_, bad.2⟩
  exact (evaluate_underRule ..).trans (of_decide_eq_true ((through_evaluate_bind ..).symm.trans bad.1))
end KL.Keyed
