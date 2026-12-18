-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManyHides.lean: zero knowledge with links for one copy under several safeguards, from that of the service. After KL/KeyedHides. -/
import KL.KeyedManySystem
import KL.KeyedHides
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Many
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
variable {K : Kits} {Key : Type} {provider : Provider K} {key : Key → K.Place × ℕ} {Valid : K.Place → K.Model → List Token → List Token → Prop}
  {IsVerdict : K.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : K.Place → List ClientRequest → Prop}
theorem each_step (h : Hash) : ∀ {n} {α : Fin n → Type} (f : ∀ i, DeterministicOracleAlgorithm (α i)), (each fun i => (f i).asExperimentStep).run h = PMF.pure fun i => (f i).evaluate h
  | 0, _, _ => congrArg PMF.pure (funext (·.elim0))
  | _ + 1, _, f => by
    simp only [each, through_run_bind, through_run_step, PMF.pure_bind, each_step h fun i => f (Fin.succ i)]
    exact congrArg PMF.pure (funext (Fin.cases (Fin.cons_zero ..) fun _ => Fin.cons_succ ..))
namespace Hides
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Simulator idealLoop realLoop)
open Proof.Hides (Coupled Reads loop_eq honestAt realLoop_run idealLoop_keeps repeating repeating_experiment replay adversary bounded run_ruled run_pure firstTold proofOf_first)
/-! ## The keyed argument over its service -/

abbrev Link (K : Kits) : Type := (K.Kit → Bytes × Bytes) × (K.Kit → Bytes × Bytes)
abbrev Sessions (K : Kits) (Key : Type) : Type := List ((Key × Option Request) × (Link K ⊕ Option (Link K) × Proof))
/-- The latest link. -/
def last (sessions : Sessions K Key) : Option (Link K) := (sessions.filterMap (·.2.getLeft?)).getLast?
/-- The turns of the service. -/
def kinds (sessions : Sessions K Key) : List Served := sessions.map fun one => if one.1.2.isSome then .batch else .link
variable (key) in
def reads : Reads (Many.linked K) (Key × Option Request) (Link K ⊕ Option (Link K) × Proof) where
  batch x := x.2.elim ⟨none, []⟩ fun request => ⟨some (key x.1).1, [(alone (key x.1).2 request, true)]⟩
  ask x := x.2.bind fun request => if request.bits.isSome then some () else none
  proof sessions x shown bitCheck := match x.2 with
    | none => .inl (linkOfAll ((shown.2.1.bind Sum.getRight?).getD noPosts))
    | some _ => .inr (last sessions, proofOf ((shown.2.1.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((shown.2.2.head?.bind (·.2)).bind (·.2)) bitCheck)
theorem allows {budget : LinkBudget} {turns} {sessions : Sessions K Key} {x : Key × Option Request} (within : CommitAndProve.Preprocessing.renewing budget.links budget.batches turns (sessions.map (·.1)) x) :
    budget.Allows (kinds sessions) (x.2.map fun _ => (key x.1).1) := by
  obtain ⟨name, _ | request⟩ := x
  · refine lt_of_eq_of_lt ?_ within.2
    rw [kinds, List.count_eq_countP, List.countP_map, List.countP_map]
    exact List.countP_congr fun one _ => by cases h : one.1.2 <;> simp [h]
  · refine lt_of_le_of_lt (List.count_le_length.trans (le_of_eq ?_)) within.2
    rw [kinds, ← List.map_reverse, ← List.map_reverse, List.takeWhile_map, List.takeWhile_map, List.length_map, List.length_map]
    congr 2; funext one; cases h : one.1.2 <;> simp [h]
theorem batchAt_last (sessions : Sessions K Key) : batchAt (kinds sessions ++ [.batch]) sessions.length = some ((kinds sessions).count .batch) := by
  have : sessions.length = (kinds sessions).length := (List.length_map ..).symm
  simp [batchAt, this]
theorem kinds_link (sessions : Sessions K Key) (name π) : kinds (sessions ++ [((name, none), π)]) = kinds sessions ++ [.link] := List.map_append
theorem kinds_batch (sessions : Sessions K Key) (name request π) : kinds (sessions ++ [((name, some request), π)]) = kinds sessions ++ [.batch] := List.map_append
theorem last_link (sessions : Sessions K Key) (x link) : last (sessions ++ [(x, .inl link)]) = some link := by simp [last]
theorem last_batch (sessions : Sessions K Key) (x π) : last (sessions ++ [(x, .inr π)]) = last sessions := by simp [last]

variable (provider key) in
abbrev lined := (linking provider key).argument
variable (provider key) in
abbrev keys : (lined provider key).Keys := Argument.Keys.withCommitKeys (A := argument provider key) (((), ()), fun name => (key name, key name))
/-- The service, which hands out the first slot of a bit check alone, and what such a bit check tells. -/
abbrev firstOnly (provider : Provider K) (budget : LinkBudget) (weights : K.Model) (safeguard : K.Safeguards) :=
  (running provider budget weights safeguard).trimming (I := Many.linked K) (firstSlots 1)
/-- One honest turn. -/
theorem real_turn {budget : LinkBudget} {weights safeguard} (hash : Hash) (coins : provider.Randomness) (sessions : Sessions K Key) (x : Key × Option Request) (state : (provider.service weights safeguard).State)
    (allowed : budget.Allows (kinds sessions) (x.2.map fun _ => (key x.1).1)) :
    Coupled (Proof.Hides.turn (reads key) ((firstOnly provider budget weights safeguard).world.at hash) sessions.length x (kinds sessions, state))
      ((honestAt (keys provider key) hash).prove (last sessions, ⟨weights, safeguard, coins, state, (kinds sessions).count .batch, (kinds sessions).count .link⟩) x ())
      fun a b => b.1 = (reads key).proof sessions x a.1.1 (((reads key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions K Key)
        a.2.1 = kinds now ∧ b.2 = (last now, ⟨weights, safeguard, coins, a.2.2, (kinds now).count .batch, (kinds now).count .link⟩) := by
  intro γ f g same
  obtain ⟨name, _ | request⟩ := x
  · replace allowed : budget.Allows (kinds sessions) (none : Option K.Place) := allowed
    simp only [Proof.Hides.turn, reads, World.at, Service.world, Service.trimming, Service.underRule, LinkingService.within, honestAt, Linking.argument, linking, argument, CommitAndProve.run_bind, run_ruled,
      bind, through_run_bind, run_underRule, Option.elim_none, Option.bind_none, if_pos allowed, run_pure, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run]
    refine congrArg _ (funext fun made => same _ _ ⟨rfl, ?_⟩)
    simp [kinds_link]; exact congrArg (·, _) (last_link ..).symm
  · replace allowed : budget.Allows (kinds sessions) (some (key name).1) := allowed
    by_cases bits : request.bits.isSome
    all_goals simp only [Proof.Hides.turn, reads, World.at, Service.world, Service.trimming, Service.underRule, LinkingService.within, honestAt, Linking.argument, linking, argument, CommitAndProve.run_bind, run_ruled,
      bind, through_run_bind, run_underRule, Option.elim_some, Option.bind_some, if_pos allowed, run_pure, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run, bits, if_true, if_false,
      Bool.false_eq_true, batchAt_last, PMF.bind_map]
    · refine congrArg₂ _ rfl (funext fun made => congrArg _ (funext fun bitCheck => (PMF.pure_bind ..).trans (same _ _ ⟨by simp [reads, bits, proofOf_first]; rfl, ?_⟩)))
      simp [kinds_batch]; exact congrArg (·, _) (last_batch ..).symm
    · refine congrArg₂ _ rfl (funext fun made => same _ _ ⟨by simp [reads, bits]; rfl, ?_⟩)
      simp [kinds_batch]; exact congrArg (·, _) (last_batch ..).symm

/-- One simulated turn. -/
theorem ideal_turn {turns} {inner : Inner K} {tells : VerifiableInference.Batch K.Place → PMF ((List Bool × List ℕ) × List ℕ)} (sessions : Sessions K Key) (x : Key × Option Request)
    (state : inner.State) (later) (log : QueryLog) (count : later.length = sessions.length)
    (told : ∀ request ∈ x.2, ∃ reports, tells ⟨(key x.1).1, [(alone (key x.1).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits]) :
    Coupled (Proof.Hides.turn (reads key) (repeating (inner.world (firstTold tells) turns)) sessions.length x ((state, later), log))
      ((simulator provider key inner turns).linked.prove (last sessions, state, log, sessions.length) x (x.2.map fun _ => ()))
      fun a b => b.1 = (reads key).proof sessions x a.1.1 (((reads key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions K Key)
        a.2.1.2.length = now.length ∧ b.2 = (last now, a.2.1.1, a.2.2, now.length) := by
  intro γ f g same
  obtain ⟨name, _ | request⟩ := x
  · simp only [Proof.Hides.turn, reads, repeating, ServiceSimulator.world, trimmedLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, simulator,
      bind, pure, Option.elim_none, Option.bind_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg₂ _ rfl (funext fun made => same _ _ ⟨rfl, ?_⟩)
    simp [count]; exact congrArg (·, _) (last_link ..).symm
  · obtain ⟨reports, told, first⟩ : ∃ reports, tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits] := told request rfl
    replace first : request.bits.isSome → reports.take 1 = request.bits.toList := fun h => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 h
      rw [first bits e, e]; rfl
    have kept : ∀ one, (later ++ [one])[sessions.length]? = some one := fun one => by simp [← count]
    by_cases bits : request.bits.isSome
    all_goals simp only [Proof.Hides.turn, reads, repeating, ServiceSimulator.world, trimmedLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, simulator, told, kept,
      bind, pure, Option.elim_some, Option.bind_some, Option.map_some, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, bits, if_true, if_false,
      Bool.false_eq_true, Prod.map, id]
    · rw [← first bits]
      refine congrArg₂ _ rfl (funext fun made => congrArg _ (funext fun bitCheck => same _ _ ⟨by simp [reads, bits, Batch.corrupted]; rfl, ?_⟩))
      simp [count]; exact congrArg (·, _) (last_batch ..).symm
    · refine congrArg₂ _ rfl (funext fun made => same _ _ ⟨by simp [reads, bits, Batch.corrupted]; rfl, ?_⟩)
      simp [count]; exact congrArg (·, _) (last_batch ..).symm

variable (provider key) in
/-- What the argument publishes, from what the service publishes. -/
def opening (commitment : Commitment) (files : Posts K) : (lined provider key).Keys × (lined provider key).Published :=
  (keys provider key, sealedModel (commitment, files.1.2.1), sealedSafeguards fun kit => ((files.2 kit).1, (files.2 kit).2.1))
variable (V : (lined provider key).Watcher) (Z : (lined provider key).Environment)
/-- The argument's view, from the service's. -/
def rebuilt (u : ServiceView (Many.linked K)) : (lined provider key).View :=
  let start := opening provider key u.commitment u.published
  replay (reads key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView (Many.linked K)) : Option (VerifiableInference.Batch (Option K.Place)) := (Z (rebuilt V Z u)).map (reads key).batch
def watching (commitment : Commitment) (files : Posts K) : Adversary (Many.linked K) :=
  let start := opening provider key commitment files
  adversary (reads key) Z (V start) ⟨start, [], [], []⟩

variable {budget : LinkBudget} {turns : ℕ} {weights : K.Model} {safeguard : K.Safeguards}
  (fair : CommitAndProve.Preprocessing.Fair (relation key Valid IsVerdict Admits).withLinks (lined provider key) (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) weights safeguard Z)
include fair
theorem fewer (v x) (chosen : Z v = some x) : v.sessions.length < turns := by simpa using (fair v x chosen).2.2.1

theorem real_eq (starts : Starts provider) (hash : Hash) : (CommitAndProve.Preprocessing.realExp (lined provider key) weights safeguard V Z).run hash =
    (((firstOnly provider budget weights safeguard).world.experiment (scheduler V Z) (watching V Z) turns).run hash).map fun u => some (rebuilt V Z u) := by
  have loop := fun coins commitment files state => loop_eq (A := lined provider key) (reads key) Z ((firstOnly provider budget weights safeguard).world.at hash) (honestAt (keys provider key) hash) (fun _ => ())
    (fun now w s => w.1 = kinds now ∧ s = (last now, ⟨weights, safeguard, coins, w.2, (kinds now).count .batch, (kinds now).count .link⟩)) (fewer Z fair)
    (fun m => PMF.bind_pure _) (fun now w s q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, w) (hash q, s) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (by rintro v ⟨_, w⟩ _ x chosen ⟨rfl, rfl⟩; exact real_turn hash coins v.sessions x w (allows (fair v x chosen).2.2))
    (rebuilt V Z) (V (opening provider key commitment files)) ⟨opening provider key commitment files, [], [], []⟩ { commitment, published := files } turns ([], state) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  rw [World.experiment_at]
  obtain ⟨coins, -⟩ := (provider.sample.run hash).support_nonempty
  let go : (Commitment × Bytes) × (K.Kit → Commitment × Bytes) × (provider.service weights safeguard).State → PMF (Option (lined provider key).View) := fun (model, guard, state) =>
    let start := (keys provider key, sealedModel model, sealedSafeguards guard)
    (idealLoop (lined provider key) (honestAt (keys provider key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (none, ⟨weights, safeguard, coins, state, 0, 0⟩)).map some
  have both := congrArg (PMF.bind · go) (starts weights safeguard (endRule.on hash))
  simp only [PMF.bind_map] at both
  refine Eq.trans ?_ (both.symm.trans ?_)
  · simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, Kits.argument, each_step, Linking.argument, linking, argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
      run_ruled, through_run_bind, through_run_step, run_pure, PMF.bind_bind, realLoop_run, Option.map_some]
    refine congrArg _ (funext fun drawn => ?_)
    let model := (provider.releaseModel weights drawn).evaluate (endRule.on hash)
    let guard kit := (provider.releaseSafeguard safeguard drawn kit).evaluate (endRule.on hash)
    let files : Posts K := ((model.1, model.2, []), fun kit => ((guard kit).1, (guard kit).2, []))
    exact congrArg (PMF.map some) ((loop drawn model.1 files ((provider.begin weights safeguard drawn).evaluate (endRule.on hash))).symm.trans (loop coins model.1 files _))
  · simp only [World.experiment, World.at, Service.world, Service.trimming, Service.underRule, LinkingService.within, run_underRule, bind, through_run_bind, run_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun started => ?_)
    exact (congrArg (PMF.map some) (loop coins started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

variable {inner : Inner K}
theorem ideal_eq {tells : VerifiableInference.Batch K.Place → PMF ((List Bool × List ℕ) × List ℕ)}
    (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits]) :
    CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (lined provider key) (simulator provider key inner turns).linked weights safeguard V Z =
      ((repeating (inner.world (firstTold tells) turns)).experiment (scheduler V Z) (watching V Z) turns).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment files state => loop_eq (A := lined provider key) (reads key) Z (repeating (inner.world (firstTold tells) turns))
    (simulator provider key inner turns).linked (fun x => (relation key Valid IsVerdict Admits).withLinks.shown x.1 weights safeguard x.2)
    (fun now w s => w.1.2.length = now.length ∧ s = (last now, w.1.1, w.2, now.length)) (fewer Z fair)
    (fun m => rfl) (by
      rintro now ⟨⟨w, later⟩, log⟩ _ q ⟨count, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, Linking.Simulator.linked, simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, count, rfl⟩))
    (by
      rintro v ⟨⟨w, later⟩, log⟩ _ x chosen ⟨count, rfl⟩
      exact ideal_turn v.sessions x w later log count
        fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening provider key commitment files)) ⟨opening provider key commitment files, [], [], []⟩ { commitment, published := files } turns ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

omit fair in
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (lined provider key)
    (simulator provider key inner turns).linked weights safeguard V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (idealLoop_keeps (simulator provider key inner turns).linked _ Z (fun log s => s.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, count⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    have renew : ∀ out ∈ (((simulator provider key inner turns).renew (state, log, count)).map fun out =>
        ((.inl out.1, some out.1, out.2) : (lined provider key).Proof × (simulator provider key inner turns).linked.State)).support, out.2.2.2.1 = log := fun out made => by
      obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
      rfl
    rcases request with _ | request
    · exact renew out made
    rcases t with _ | t
    · exact renew out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 inward
    by_cases bits : request.bits.isSome <;> simp only [bits, if_true, if_false, Bool.false_eq_true] at rest <;> obtain ⟨two, -, ends⟩ := (PMF.mem_support_bind_iff ..).1 rest <;>
      rw [(PMF.mem_support_pure_iff ..).1 ends]

/-- The distance, against a watcher within the limits of the service. -/
theorem near (starts : Starts provider) {admits : K.Place → List ClientRequest → Prop} (takes : Takes key Valid Admits admits weights) {tells : VerifiableInference.Batch K.Place → PMF ((List Bool × List ℕ) × List ℕ)}
    (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    {most t : ℕ} {error} (few : turns ≤ most) (le : t ≤ most) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner (firstOnly provider budget weights safeguard) (firstTold tells) (Limits.withLinks ⟨admits, turns, most, most⟩) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (lined provider key) weights safeguard V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (lined provider key)
        (simulator provider key inner turns).linked weights safeguard V Z) T) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads key).batch = some batch from mem)
      · rfl
      · exact takes name request ((fair _ _ chosen).1 request rfl).1 ((fair _ _ chosen).2.1 request rfl),
    fun _ _ => bounded _ Z (fewer Z fair) _ ⟨_, [], [], []⟩ t _ _ (bound _) le few, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u)) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (lined provider key) weights safeguard V Z) (fun _ => T) =
      Prob ((firstOnly provider budget weights safeguard).world.experiment (scheduler V Z) (watching V Z) turns) ((fun u => some (rebuilt V Z u)) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair starts hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair told, repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Hides
end KL.Keyed.Many
