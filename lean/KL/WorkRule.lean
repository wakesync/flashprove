-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WorkRule.lean: a service with all honest parties under the rule on proofs of work (the last number of a search passes if no smaller one does). It is secure if the plain one is sound, hides,
and is complete where searches find; each error grows by 2^-250. -/
import KL.WorkIop
import FaceProof.OneRequestCore
set_option autoImplicit false
noncomputable section
namespace KL
open VerifiableInference FlashProve FlashProve.Compiler MeasureTheory
open scoped ENNReal

/-- Committer, prover, verifier and service read the hash function through endRule. -/
@[reducible] def ruled (S : ProofService) : ProofService :=
  { S with
    sampleRandomness := fun provider mode => (S.sampleRandomness provider mode).underRule endRule
    commit := fun mode weights randomness => (S.commit mode weights randomness).underRule endRule
    prove := fun provider mode weights randomness prompt output => (S.prove provider mode weights randomness prompt output).underRule endRule
    verify := fun mode commitment prompt output proof => (S.verify mode commitment prompt output proof).underRule endRule
    service := fun provider weights => (S.service provider weights).underRule endRule }

variable {rule : HashRule} {δ : ℝ≥0∞}
theorem underRule_bind {α β : Type} (k : α → RandomizedOracleAlgorithm β) :
    ∀ a : RandomizedOracleAlgorithm α, (a.bind k).underRule rule = (a.underRule rule).bind fun x => (k x).underRule rule
  | .done _ => rfl
  | .query x n => (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => underRule_bind k (n d))).trans
      (RandomizedOracleAlgorithm.bind_assoc (rule x).asExperimentStep (fun d => (n d).underRule rule) fun x => (k x).underRule rule).symm
  | .sample _ n => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun d => underRule_bind k (n d))

theorem soundAtEach_ruled (r : rule.Rare δ) {system : ArgumentSystem} {extractor claim variants ε} (s : SoundAtEachWith system extractor claim variants ε) :
    SoundAtEachWith (system.underRule rule) extractor claim variants fun q => ε q + δ := fun cq pq St com hc prover hp =>
  (r.prob (fun h e => by
    have ve c : ∀ l, ((system.underRule rule).verifyEach c l).run h = (system.verifyEach c l).run h := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [ArgumentSystem.verifyEach, bind, through_run_bind, through_run_step, ih]
        simp only [ArgumentSystem.underRule, evaluate_underRule, e]
    show _ = RandomizedOracleAlgorithm.run h (com.withQueryLog.bind fun a => (prover a.1.2).bind fun v =>
      (system.verifyEach a.1.1 ((variants v.1).map (·, v.2.1, v.2.2))).bind fun r => .done (extractor a.1.1 a.2, r))
    rw [through_run_bind]
    simp only [bind, through_run_bind, ve]
    rfl) _).trans (add_le_add (s cq pq St com hc prover hp) le_rfl)

theorem secure_ruled {S : ProofService} {extractor simulator ε ζ} (sound : S.IsSoundWith extractor ε)
    (complete : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits fun hash view => SearchesFind hash →
      S.ServesClients provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights)))
    (hides : ∀ provider weights, ZeroKnowledgeBy (simulator (S.toClients (S.announcement provider))) ((S.service provider weights).showing S.posted)
      (S.clientLeak (S.claimChoice provider) weights) { S.limits with parts := 0 } ζ) :
    (ruled S).IsSecureWith extractor simulator (fun q => ε q + 1 / 2 ^ 250) (ζ + 1 / 2 ^ 250) where
  claimsAVariant := sound.claimsAVariant
  sound provider mode := (sound.sound provider mode).underRule endRule_rare
  soundAtEachVariant provider mode := soundAtEach_ruled endRule_rare (sound.soundAtEachVariant provider mode)
  binds provider mode := (sound.binds provider mode).underRule endRule_rare
  complete provider weights run hash view seen := by
    have := Compiler.Proof.underRule_of_found (complete provider weights) (fun _ _ _ => id) run hash view seen
    simpa only [ProofSystem.ServesClients, evaluate_underRule] using this
  hidesFromClients provider weights := by
    have e : ((S.service provider weights).underRule endRule).showing S.posted = ((S.service provider weights).showing S.posted).underRule endRule := by
      simp only [Service.showing, Service.underRule, underRule_bind]; rfl
    exact e ▸ (hides provider weights).underRule endRule_rare

/-! ## One request at a time -/

section
open CommitAndProve
theorem pr_near (r : rule.Rare δ) {α : Type} {a b : OracleAlgorithm 256 α} (same : ∀ h, rule.on h = h → a.run h = b.run h) (E : Set α) :
    Pr a (fun _ => E) ≤ Pr b (fun _ => E) + δ := by
  obtain ⟨T, m, le, off⟩ := r
  refine le_trans (lintegral_mono (g := fun h => PrCoins h b E + T.indicator 1 h) fun h => ?_) ?_
  · by_cases t : h ∈ T
    · refine le_trans ?_ le_add_self
      rw [Set.indicator_of_mem t]
      exact ((a.run h).toOuterMeasure.mono (Set.subset_univ _)).trans (le_of_eq (by simp [PMF.toOuterMeasure_apply]))
    · rw [PrCoins, same h (off h t)]; exact le_self_add
  · rw [lintegral_add_right _ (measurable_one.indicator m), lintegral_indicator_one m]
    exact add_le_add le_rfl le

variable {I X W PP IVK ISK Pf : Type} {R : IndexedRelation I X W PP} {A B : Argument 256 I X W IVK ISK Pf}
/-- The same runs at this hash function. -/
def Alike (A B : Argument 256 I X W IVK ISK Pf) (h : Hash) : Prop :=
  (∀ i, (A.C i).run h = (B.C i).run h) ∧ (∀ s x w, (A.P s x w).run h = (B.P s x w).run h) ∧ ∀ k x π, (A.V k x π).run h = (B.V k x π).run h
theorem Alike.loop {h} (e : Alike A B h) (Z isk) : ∀ (V : AdvVerifier 256 X Pf) n v, (realLoop A Z isk V n v).run h = (realLoop B Z isk V n v).run h
  | .halt, _, _ => by simp only [realLoop]
  | .query q k, n, v => by simp only [realLoop, OracleAlgorithm.run]; exact loop e Z isk (k _) n _
  | .sample m k, n, v => by simp only [realLoop, OracleAlgorithm.run]; exact congrArg _ (funext fun r => loop e Z isk (k r) n _)
  | .request _, 0, _ => by simp only [realLoop]
  | .request k, n + 1, v => by
    rw [realLoop, realLoop]
    cases Z v with
    | none => rfl
    | some xw =>
      show ((A.P isk xw.1 xw.2).bind _).run h = ((B.P isk xw.1 xw.2).bind _).run h
      rw [CommitAndProve.run_bind, CommitAndProve.run_bind, e.2.1]
      exact congrArg _ (funext fun π => loop e Z isk (k xw.1 π) n _)
theorem private_near (r : rule.Rare δ) (same : ∀ h, rule.on h = h → Alike A B h) {S ζ} (z : HasStrongIndexPrivacyWith R B S ζ) :
    HasStrongIndexPrivacyWith R A S fun a b => ζ a b + δ := fun i Z valid q V n few => by
  refine ⟨iSup_le fun E => ?_, (z i Z valid q V n few).2⟩
  have same h (e : rule.on h = h) : (realExp A V Z i n).run h = (realExp B V Z i n).run h := by
    simp only [realExp, CommitAndProve.bind_eq, CommitAndProve.run_bind, (same h e).1, (same h e).loop]
  have a := pr_near r same E
  have b := pr_near r (fun h e => (same h e).symm) E
  have c := max_le_iff.1 ((le_iSup _ E).trans (z i Z valid q V n few).1)
  refine max_le (tsub_le_iff_right.2 (a.trans ?_)) (tsub_le_iff_right.2 ?_)
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 c.1) le_rfl
  · refine (tsub_le_iff_right.1 c.2).trans ((add_le_add le_rfl b).trans (le_of_eq ?_))
    rw [add_assoc, add_comm δ]
theorem alike_ruled (system : ArgumentSystem) (h) (e : rule.on h = h) : Alike (system.underRule rule).asArgument system.asArgument h := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [ArgumentSystem.asArgument, RandomizedOracleAlgorithm.run_toCommitAndProve, bind, through_run_bind, through_run_step, ArgumentSystem.underRule, run_underRule, evaluate_underRule, e]
end

open Iop in
theorem proveFound {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
    {layout : FamilyLayout T.Mode family.Name T.Proof} {provers : Iop.Provers family Secrets Tape} (draws : Draws T Tape) (nextToken) {claims : ServiceClaims T}
    (other : OtherFiles (laidOut family layout provers draws) Tape) {mode provider weights property} (complete : provers.Complete claims provider weights property) (fit : provers.FitFound layout)
    {prompt output} (related : claims.relation mode weights prompt output) (alone : claims.limits.admits mode [⟨0, prompt, output⟩])
    (same : claims.claimed (claims.claimChoice provider) weights mode ⟨0, prompt, output⟩ = ⟨0, prompt, output⟩) (hash) (finds : SearchesFind hash) :
    let system := (compile family layout provers draws nextToken claims other).system provider mode
    ∀ randomness, ∀ proof ∈ ((system.prove weights randomness prompt output).run hash).support,
      system.accepts hash ((system.commit weights randomness).evaluate hash) prompt output proof = true := by
  intro system randomness proof made
  have unfolded : system.prove weights randomness prompt output = _ := if_pos related
  rw [unfolded] at made
  obtain ⟨tape, -, made⟩ := Compiler.Proof.mem_bind made
  obtain ⟨names, -, made⟩ := Compiler.Proof.mem_bind made
  replace made := Compiler.Proof.mem_step made
  obtain rfl := Compiler.Proof.mem_done made
  have found := (Iop.Proof.found_laidOut provers draws claims provider complete fit (property' := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) mode _ alone randomness tape).2
  simp only [List.map_cons, List.map_nil, same] at found
  obtain ⟨a, b, c⟩ := (found 0 _ rfl).2 related
  have kept := Compiler.Proof.family_acceptsFound _ nextToken claims other provider weights randomness tape _ names _ hash finds c
  simp only [a, b] at kept
  exact kept
end KL
