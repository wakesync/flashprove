-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceManyWrap.lean: the steps of KL/KeyedManyWrap with a key for each commitment. Keys and checks are those of KL/KeyedOnceKitsIndexed. After KL/OnceSchemeSecure. -/
import KL.KeyedManyWrap
import KL.KeyedOnceKitsSteps
import KL.OnceSchemeSecure
set_option linter.unusedSectionVars false
noncomputable section
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Prob Sealed
open scoped ENNReal Classical
variable {I : Interface} {X A B : Type}
/-- The same simulator, which doesn't show the further value. -/
def ServiceSimulator.unshown (S : ServiceSimulator (I.also X) A B) : ServiceSimulator I A B := { S with start n := (S.start n).map fun y => (y.1, y.2.1.1, y.2.2) }
namespace Mix
variable {first : RandomizedOracleAlgorithm X} {t : Service I} {s : X → Service I} {S : ServiceSimulator (I.also X) A B} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {ε : ℝ≥0∞}
/-- As Mix.hides, for any simulator. -/
theorem unshown (a : Real first t s) (zk : ZeroKnowledgeBy S (Service.after first s) leak limits ε) : ZeroKnowledgeBy S.unshown t leak limits ε := fun run => by
  let wide : Run (I.also X) limits := ⟨fun v => run.scheduler v.without, fun c p => widen X (run.adversary c p.1), run.batchCount, fun _ => run.fits _, fun _ _ => (widen_back _).2 _ _ _ (run.bounded ..), run.few⟩
  have back x : given wide x = run := by obtain ⟨_, _, _, _, _, _⟩ := run; simp only [given, wide, (widen_back _).1]; rfl
  have u h : (real t run).run h = ((real (Service.after first s) wide).run h).map (·.without) := by
    rw [a, real_eq]; simp only [back, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; exact congrArg _ (funext fun _ => (PMF.bind_pure _).symm)
  have v : run.ideal S.unshown leak = (wide.ideal S leak).map (·.without) := by
    simp only [Run.ideal, World.experiment, ServiceSimulator.world, ServiceSimulator.unshown, bind, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    have k := Sealed.steps (W := S.unshown.world leak run.batchCount) (W' := S.world leak run.batchCount) id rfl (fun _ _ => (PMF.map_id _).symm) (fun _ _ => (PMF.map_id _).symm) (fun _ _ _ => (PMF.map_id _).symm)
      wide.scheduler y.2.1.2 (widen X (run.adversary y.1 y.2.1.1)) run.batchCount { commitment := y.1, published := y.2.1.1 } (y.2.2, [])
    rw [(widen_back _).1] at k
    exact Eq.symm ((congrArg (PMF.map ServiceView.without) k).trans ((PMF.map_comp ..).trans (PMF.map_id _)))
  obtain ⟨near, once⟩ := zk wide
  intro ideal; rw [show ideal = _ from v]
  refine ⟨iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((·.without) ⁻¹' E)).trans near), (event_map' ..).trans once⟩
  simp only [VerifiableInference.Prob, u, event_map']; rfl
theorem Real.trimming (a : Real first t s) (cut) : Real first (t.trimming cut) fun x => (s x).trimming cut := fun _ run h => by
  have k (t : Service I) : (real (t.trimming cut) run).run h = ((real t (OwnSlot.cutRun cut run)).run h).map (OwnSlot.cutView cut) := by
    rw [real, show (t.trimming cut).world = OwnSlot.cutWorld cut t.world from rfl, OwnSlot.cut_experiment]; exact Ride.run_map ..
  rw [k, a]; simp only [Ride.run_bind, PMF.map_bind, k]
end Mix
theorem ZeroKnowledgeBy.ruledFirst {S : ServiceSimulator I A B} {t : Service I} {rule cut leak limits ε} (zk : ZeroKnowledgeBy S ((t.trimming cut).underRule rule) leak limits ε) :
    ZeroKnowledgeBy S ((t.underRule rule).trimming cut) leak limits ε := fun run => by
  have e h : (real ((t.underRule rule).trimming cut) run).run h = (real ((t.trimming cut).underRule rule) run).run h := by
    simp only [real, World.experiment, bind, Ride.run_bind]
    refine congrArg _ (funext fun y => ?_)
    erw [World.steps_at, World.steps_at]
    refine Mix.steps (W := ((t.trimming cut).underRule rule).world.at h) (W' := ((t.underRule rule).trimming cut).world.at h) id rfl (fun _ _ => (PMF.map_id _).symm) (fun _ _ => (PMF.map_id _).symm) (fun _ _ _ => .trans ?_ (PMF.map_id _).symm) ..
    simp only [World.at, Service.world, Service.trimming, Service.underRule, Ride.run_bind, run_underRule, RandomizedOracleAlgorithm.run]; rfl
  have k := zk run
  unfold VerifiableInference.Prob at k ⊢; simp only [e]; exact k
end VerifiableInference
namespace KL.Keyed.Many
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} {X : Type}
/-- The provider hashes first, and serves at the value that it finds. -/
def Provider.behind (first : Det X) (provider : X → Provider K) : Provider K where
  service model safeguards := .behind first.asExperimentStep fun x => (provider x).service model safeguards
  Randomness := Σ x, (provider x).Randomness
  sample := first.asExperimentStep.bind fun x => (provider x).sample.bind fun drawn => .done ⟨x, drawn⟩
  releaseModel model r := (provider r.1).releaseModel model r.2
  releaseSafeguard safeguards r := (provider r.1).releaseSafeguard safeguards r.2
  begin model safeguards r := ((provider r.1).begin model safeguards r.2).bind fun state => .done ⟨r.1, state⟩
  modelCoins model r := (provider r.1).modelCoins model r.2
  safeguardCoins safeguards r := (provider r.1).safeguardCoins safeguards r.2
namespace Once
variable (Y : K.Outers) (provider : Provider K) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- **The commit keys** are those of kits, with their indexer, pasting and checks. -/
def ahead : CommitKeys (Seals.linking Y.seals provider key index) := let O := Y.ahead (fun _ => provider.idle) key index
  ⟨O.ModelKey, O.SafeguardsKey, O.index, O.pasteModel, O.pasteSafeguards, O.checkModel, O.checkSafeguards, O.checkLink⟩
/-- Argument, links, extractor and simulator. -/
def named (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : Inner K) (count : ℕ) : Named 256 Key K.Model K.Safeguards Request Unit :=
  (ahead Y provider key index).named (Seals.extractor Y.seals provider key index model safeguards) (Seals.simulator Y.seals provider key index (simulator provider _ inner count))
/-- The same provider, beside verifiers that hold these one-time indexes. -/
def held (made : Y.Made) : Provider (Y.held made) :=
  ⟨provider.service, provider.Randomness, provider.sample, provider.releaseModel, provider.releaseSafeguard, provider.begin, provider.modelCoins, provider.safeguardCoins⟩
variable {Y provider key index}
namespace Proof
theorem starts {first : Det X} {each : X → Provider K} (k : ∀ x, Starts (each x)) : Starts (.behind first each) := fun w s h => by
  have k := congrArg (PMF.map fun y => (y.1, y.2.1, (⟨first.evaluate h, y.2.2⟩ : Σ x, ((each x).service w s).State))) (k (first.evaluate h) w s h)
  simp only [Provider.behind, LinkingService.behind, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_comp, through_evaluate_bind] at k ⊢
  simp only [PMF.map_bind, PMF.pure_map]; exact k
theorem opening {Key} {key : Key → K.Place × ℕ} (opens : Opens provider) (model safeguards) : CommitAndProve.Pr (openExp (linking provider key).argument model safeguards) (fun _ => {some false}) ≤ 0 := by
  refine Keyed.Proof.Serving.never fun f out m₀ bad => ?_
  obtain ⟨w', m, e⟩ := keys m₀
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := Keyed.Proof.Serving.mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := Keyed.Proof.Serving.mem_then.1 m
  obtain ⟨r, hr, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl⟩ := committed m₁ m₂
  obtain ⟨a, ha, m⟩ := Keyed.Proof.Serving.mem_then.1 m
  obtain ⟨b, hb, m⟩ := Keyed.Proof.Serving.mem_then.1 m
  obtain ⟨u, v⟩ := opens model safeguards r (endRule.on f)
  erw [Keyed.Proof.Serving.run_decides (by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos u.symm), PMF.mem_support_pure_iff] at ha
  erw [Keyed.Proof.Serving.run_decides (Keyed.Proof.at_forM.2 fun j _ => by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos (v j).symm), PMF.mem_support_pure_iff] at hb
  rw [e, Keyed.Proof.Serving.mem_done.1 m, ha, hb] at bad; cases bad
variable {first : Det X} {each : X → Provider K}
def kept (x) {made} (st : (held Y (each x) made).State) : (Provider.behind first each).State := ⟨st.model, st.safeguards, ⟨x, st.randomness⟩, ⟨x, st.state⟩, st.batches, st.links⟩
theorem kept_steps {Key : Type} {key : Key → K.Place × ℕ} (f x) {made} (st) : let P := Provider.behind first each; let Q := held Y (each x) made
    (∀ pk request, ((argument P key).prove pk (kept x st) request).run f = (((argument Q key).prove pk st request).run f).map (Prod.map id (kept x))) ∧
    ((linking P key).renew ((), ()) (kept x st)).run f = (((linking Q key).renew ((), ()) st).run f).map fun o => (o.1, o.2.1, kept x o.2.2) := by
  refine ⟨fun pk request => ?_, ?_⟩ <;> simp only [argument, linking, held, Provider.behind, LinkingService.behind, kept, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · refine congrArg _ (funext fun y => ?_); split <;> simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> rfl
  · rfl
theorem run_verify (hash : Hash) (keys vk) (model safeguard : K.Kit → Sealed) : ∀ request proof, ((ahead Y provider key index).linking.argument.verify (keys, vk) model safeguard request proof).run hash =
    PMF.pure (Kits.Outers.Proof.lastStep Y (endRule.on hash) (fun kit => (keys.1.2 kit).1, fun kit => (keys.2.2 kit).1) vk model safeguard request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
theorem runs {K : Kits} {X : K.Seals} {provider : Provider K} {key : Key → X.Place × ℕ} {index} (f) : (Seals.argument X provider key index).index.run f = .pure (some (Seals.Proof.keys X provider key index endRule (index.evaluate (endRule.on f)))) := by
  simp only [Seals.argumentBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
end Proof
open KL.Keyed.Once.Proof (open_run pure_inj under_of_direct linked_of_direct request_held pasted_held)
variable {first each turns links N : ℕ} {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
  (honest : ∀ h kit, (Y.outer kit).Honest h ((Y.outer kit).make.evaluate h)) {step : Det X} {serving : X → Provider K}
include same has honest in
set_option maxHeartbeats 800000 in
/-- **Completeness**, from that at the one-time indexes of each hash function, beside verifiers that hold them. -/
theorem completeness (short : FewAlg index first Any ∧ ∀ made place own heads proof, FewAlg ((Y.heldSeals made).pasted place own heads proof) each Any)
    (indexed : ∀ h name, (Y.seals.sealing (key name).1.1).Honest h (index.evaluate h name) (key name).1.2) (opened : ∀ x, Opens (serving x))
    (below : ∀ h, let made := Y.make.evaluate h; Completeness R.withLinks (linking (held Y (serving (step.evaluate h)) made) ((Y.heldSeals made).names key)).argument (renewing links N turns) 0) :
    Completeness R'.withLinks (ahead Y (.behind step serving) key index).linking.argument (renewing links N turns) 0 := by
  let P := Provider.behind step serving
  refine CommitKeys.completeness (fun f => ⟨_, Proof.runs f⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_))
    (Proof.opening (provider := P) (key := Y.seals.names key) (fun w s r h => opened r.1 w s r.2 h) w s)) fun f names e => ?_
  · rw [open_run (keys := (Seals.Proof.keys Y.seals P key index endRule (index.evaluate (endRule.on f))).withCommitKeys) (by simp only [Linking.argument, CommitAndProve.run_bind, Proof.runs, PMF.pure_bind]; rfl), open_run (keys := Hides.keys P _) rfl]
    simp only [Argument.opens, Linking.argument, Seals.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (pure_inj (e.symm.trans (Proof.runs f)))
  let h := endRule.on f; let x := step.evaluate h; let once := Y.make.evaluate h; let made := index.evaluate h; let Z := Y.heldSeals once; let Q := held Y (serving x) once
  have own kit : once kit = (Y.outer kit).make.evaluate h := congrFun (DeterministicOracleAlgorithm.evaluate_each ..) kit
  have fair kit : (Y.outer kit).Honest h (once kit) := own kit ▸ honest h kit
  refine ⟨(Seals.linking Z Q key index).argument, ⟨fun s => .done ((Seals.Proof.keys Y.seals P key index endRule made).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, Proof.kept x st.2.2)⟩,
    (Seals.Proof.keys Z Q key index endRule made).withCommitKeys, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    Seals.completeness (X := Z) (provider := Q) (key := key) same ⟨short.1, short.2 once⟩ (fun h name => (indexed h name).held _) (below h), fun p => ?_⟩
  iterate 2 · simp only [Linking.argument, CommitAndProve.run_bind, Proof.runs, PMF.pure_bind]; rfl
  · simp only [Argument.commits, Linking.argument, Seals.argumentBy, argument, P, Q, held, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, each_step, through_evaluate_bind]; rfl
  · cases request
    · simp only [Linking.argument, Seals.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [(Proof.kept_steps f x st.2.2).2, PMF.bind_map]; rfl
    · simp only [Linking.argument, Seals.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, Kits.Seals.pasted, Z, pasted_held (has _)]
      erw [(Proof.kept_steps f x st.2.2).1, PMF.bind_map]; rfl
  intro q _ keys a b
  have k : keys = Y.keysOf once := through_evaluate_bind ..
  rw [k]
  replace a := fun kit => Kits.Proof.model_at (K := Y.held once) (isSome_unit.2 (CommitKeys.decides_iff.1 a)) kit
  replace b := fun kit => Kits.Proof.safeguard_at (K := Y.held once) (isSome_unit.2 (CommitKeys.decides_iff.1 b)) kit
  refine ⟨⟨?_, ?_⟩, fun name request π yes => (passes_iff (Proof.run_verify ..)).2 ?_⟩
  · refine Kits.Outers.Proof.model_iff.2 fun kit => ⟨(a kit).1, ?_⟩
    have u := under_of_direct (fair kit).model (a kit).2
    simp only [ahead, Kits.Outers.ahead]; erw [DeterministicOracleAlgorithm.evaluate_each]; simp only [through_evaluate_bind]; erw [← own kit]; exact u
  · refine Kits.Outers.Proof.safeguards_iff.2 fun kit => ⟨(b kit).1, ?_⟩
    have u := under_of_direct ((fair kit).safeguard _ (has kit)) (b kit).2
    simp only [ahead, Kits.Outers.ahead]; erw [DeterministicOracleAlgorithm.evaluate_each]; simp only [through_evaluate_bind]; erw [← own kit]; exact u
  replace yes := (passes_iff (Seals.Proof.run_verify ..)).1 yes
  have e m g : (Y.held once).checkLinks m g = Kits.Outers.checkLinks (fun kit => ((Y.keysOf once).1 kit).1, fun kit => ((Y.keysOf once).2 kit).1) m g := funext₂ fun l π => congrArg K.forAll (funext fun kit =>
    congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a ((m kit).1, (l kit).1) (π kit).1 >>= fun _ => b ((g kit).1, (l kit).2) (π kit).2) (linked_of_direct (fair kit).model (K.modes kit).modelLink) (linked_of_direct ((fair kit).safeguard _ (has kit)) (K.modes kit).safeguardLink))
  match request, π, yes with
  | none, .inl l, yes => exact (congrArg (fun c : _ → _ → Check Unit => (Check.at h (c l.1 l.2)).isSome) (e ..)).symm.trans yes
  | some _, .inr (none, _), yes => exact isSome_unit.2 (request_held (has _) _ (isSome_unit.1 yes))
  | some _, .inr (some l, _), yes =>
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 yes
    exact Bool.and_eq_true_iff.2 ⟨(congrArg (fun c : _ → _ → Check Unit => (Check.at h (c l.1 l.2)).isSome) (e ..)).symm.trans u, isSome_unit.2 (request_held (has _) _ (isSome_unit.1 v))⟩
section
variable {other : Y.Made → K.Provider} {e e' ε}
theorem cheats {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} : let O := Y.ahead other key index; let O' := ahead Y provider key index
    CheatsAtMost O.linking.argument (O.linking.extractor (O.extractor (Y.seals.extractor _ key index e e'))) judge Wrong ε → CheatsAtMost O'.linking.argument (O'.linking.extractor (O'.extractor (Seals.extractor Y.seals provider key index e e'))) judge Wrong ε := by
  intro O O' k a b St c p u v
  have same {α : Type} (rest) : O'.linking.argument.withKeysAndTrace (α := α) rest = O.linking.argument.withKeysAndTrace rest := by
    have i : O'.linking.argument.index = O.linking.argument.index := by
      simp only [O, O', Linking.argument, CommitKeys.argument, Seals.argumentBy, Kits.Seals.argumentBy, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
    unfold Argument.withKeysAndTrace; rw [i]
    exact congrArg (OracleAlgorithm.bind _) (funext fun | (none, _) => rfl | (some _, _) => rfl)
  rw [same]; exact k a b St c p u v
set_option maxHeartbeats 800000 in
/-- Soundness speaks of indexer and verifiers alone, so it is that of kits. -/
theorem sound {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} : let O := Y.ahead other key index; let O' := ahead Y provider key index
    Soundness R O.linking.argument (O.linking.extractor (O.extractor (Y.seals.extractor _ key index e e'))) ε → Soundness R O'.linking.argument (O'.linking.extractor (O'.extractor (Seals.extractor Y.seals provider key index e e'))) ε := by
  intro O O' s
  have same : O'.linking.argument.acceptsAll = O.linking.argument.acceptsAll := funext₃ fun _ _ _ => funext fun ⟨_, _, r, π⟩ => by rcases r with _ | _ <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
  unfold Soundness; rw [same]; exact cheats s
end
open Kits Keyed.Proof in
include same in
/-- **All four**, with what kits give under the new keys. -/
theorem secure {other : Y.Made → K.Provider} {e e' model safeguards} {n m : ℕ} {β ε : ℕ → ℝ≥0∞} {inner count ζ ζ'} (few : N ≤ turns) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
    (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (joins : K.Joins e e' model safeguards) (bound : K.Opened e e' (index.underRule endRule) β) (within : ∀ q, β (q + n) ≤ ε q)
    (hidden : ZeroKnowledge R.withLinks (linking provider (Y.seals.names key)).argument (renewing links N turns) (simulator provider _ inner count).linked ζ)
    (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') :
    let O := Y.ahead other key index; let A := O.linking.argument; let E := O.linking.extractor (O.extractor (Y.seals.extractor _ key index model safeguards))
    (∀ made, (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any) →
    Completeness R'.withLinks (ahead Y provider key index).linking.argument (renewing links N turns) 0 → Soundness R'.withLinks A E (fun a b => ε (a + b)) →
    (CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
      CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b)) →
    (named Y provider key index model safeguards inner count).Secure R' N links turns 0 (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  intro O A E pastes complete right members
  let O' := ahead Y provider key index
  have brief : FewAlg O'.index n fun made => (∀ c π, FewAlg (O'.pasteModel made.1 c π) m Any) ∧ ∀ c π, FewAlg (O'.pasteSafeguards made.2 c π) m Any := FewAlg.bind once.1 (fun x _ => pastes x) le_rfl
  have ruled : O'.index.underRule endRule = O'.index := (Keyed.Once.Proof.ruled_bind ..).trans (by rw [once.2]; rfl)
  have a := cheats (provider := provider) members.1; have b := cheats (provider := provider) members.2
  refine CommitKeys.secure (β := β) (fun f => ⟨_, Proof.runs f⟩) brief ruled few complete (sound right) ⟨a, b⟩ ⟨?_, ?_⟩ within (Seals.zeroKnowledge (X := Y.seals) (provider := provider) (key := key) same short hidden) small <;>
  refine Indexed.Proof.cheats_of (A := (Seals.linking Y.seals provider key index).argument) (keys := fun made => (Seals.Proof.keys Y.seals provider key index endRule made).withCommitKeys) (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
    (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · exact otherModel joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) bound id fun _ _ m => m.2
  · exact otherSafeguards joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) bound id fun _ _ m => m.2
theorem givesKeys : (ahead Y provider key index).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, Proof.runs f⟩
end Once
end KL.Keyed.Many
