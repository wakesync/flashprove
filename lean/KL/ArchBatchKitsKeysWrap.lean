-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsKeysWrap.lean: what carries over to other steps of the prover of batches: zero knowledge through indexer, commit keys and digests, games of cheating, and completeness where the steps give nothing new. After KL/KeyedGRunKitsKeysWrap. -/
import KL.ArchBatchKitsKeys
import KL.ArchBatchKitsOwn
set_option linter.unusedSectionVars false
noncomputable section
namespace CommitAndProve.Preprocessing
/-- Completeness with error 0 passes to a prover that gives only what another can give. -/
theorem servesWithin {K M G Rq Sh : Type} {A : Argument 256 K M G Rq} {R : Relation K M G Rq Sh} {budget} {ModelState State : Type} {index commitModel commitSafeguards modelCoins safeguardsCoins prove verify} :
    let B : Argument 256 K M G Rq := { A with ModelState, State, index, commitModel, commitSafeguards, modelCoins, safeguardsCoins, prove, verify }
    verify = A.verify → (∀ f, ∃ keys, A.index.run f = .pure (some keys) ∧ index.run f = .pure (some keys)) → ∀ Rel : State → A.State → Prop,
    (∀ f ck w s, ∀ a ∈ ((B.commits ck w s).run f).support, ∃ σ, (a.1, σ) ∈ ((A.commits ck w s).run f).support ∧ Rel a.2 σ) →
    (∀ f pk s' σ x, Rel s' σ → ∀ a ∈ ((prove pk s' x).run f).support, ∃ τ, (a.1, τ) ∈ ((A.prove pk σ x).run f).support ∧ Rel a.2 τ) →
    (∀ w s, Pr (openExp B w s) (fun _ => {some false}) ≤ 0) → Completeness R A budget 0 → Completeness R B budget 0 := by
  rintro B rfl runs Rel commits proves opens k
  refine ⟨opens, fun w s V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun u m₀ ⟨v, e, bad⟩ => ?_))⟩
  refine Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (le_antisymm (k.serves w s V Z fair f) zero_le)) (show u ∈ ((realExp A w s V Z).run f).support from ?_) ⟨v, e, bad⟩
  clear bad e v
  obtain ⟨keys, a, b⟩ := runs f
  rw [Wraps.real_run (A := B) b] at m₀; rw [Wraps.real_run a]
  obtain ⟨o, m₁, u₁⟩ := (PMF.mem_support_bind_iff ..).1 m₀; obtain ⟨v, u₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 u₁
  obtain ⟨σ, x, r⟩ := commits f _ w s o m₁
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, x, (PMF.mem_support_map_iff ..).2 ⟨v, Wrap.loop_within (W := Wraps.honest A keys f) (W' := Wraps.honest B keys f) Rel ?_ ?_ _ _ _ _ r v u₂, rfl⟩⟩
  · intro s' σ q r o m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl, r⟩
  · exact fun s' σ x r o m => let ⟨τ, v, r⟩ := proves f _ s' σ x.2 r o m; ⟨_, v, rfl, r⟩
end CommitAndProve.Preprocessing
namespace KL.Keyed.InBatches.Kits.Steps
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Seals.ByKit (heads heads_link)
open KL.Keyed.InBatches.Kits.Proof (Brief brief_of aheadKeys ownKeys allKeys)
local notation "Det" => DeterministicOracleAlgorithm
attribute [local irreducible] endRule
variable {K : Keyed.Kits} {Key : Type} {T : Steps K}
variable (T) in
abbrev directLinked (provider : K.Provider) (key : Key → K.Place) := ((T.directBatches provider key).linkingByKey (T.directLinks provider key)).argument fun name => (key name).1
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)}
variable (T X provider key index) in
abbrev sealedLinked (rule) := ((T.sealedBatches X provider key index rule).linkingByKey (T.sealedLinks X provider key index rule)).argument fun name => (key name).1
variable (T provider key) in
def wraps {rule first each} (brief : Brief X index rule first each) (turns : ℕ) : Wraps (directLinked T provider (tagged X key)) (sealedLinked T X provider key index rule) where
  Held := Key → Paths.Indexed X.Tag
  names := Argument.Keys.withGroups (A := (T.directBatches provider (tagged X key)).argument) _ (((), ()), fun name => (zero (tagged X key) name, zero (tagged X key) name))
  index := index.underRule rule
  keys made := Argument.Keys.withGroups (A := (T.sealedBatches X provider key index rule).argument) _ (Seals.Proof.keys X provider (zero key) index rule made)
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste := (Kits.Proof.wraps provider key brief turns).paste
  state _ files st := (st.1, heads files fun kit => (st.1 kit).head?, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := (Kits.Proof.wraps provider key brief turns).few
  commits f made model guard := by
    simp only [Argument.commits, LinkingByKey.argument, Batching.argument, sealed, Keyed.Kits.Steps.sealed, direct, Keyed.Kits.Steps.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [LinkingByKey.argument, Batching.linkingByKey, sealedLinks, Keyed.Kits.Steps.sealedByKit, directLinks, Keyed.Kits.Steps.byKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]
      exact congrArg₂ _ rfl (funext fun out => congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link files st.1 _ (out.1, out.2.1)))
    · simp only [LinkingByKey.argument, Batching.argument, sealedBatches, directBatches, Kits.Proof.wraps, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      refine congrArg₂ _ rfl (funext fun a => ?_)
      exact congrArg (fun x => PMF.pure (x, _)) (Eq.symm ((through_evaluate_bind ..).trans (congrArg (fun y => Sum.inr (_, y, _)) (evaluate_underRule ..))))
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Brief X index rule first each) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit}
theorem carries : (wraps T provider key brief turns).Carries (withTags X.Tag R).withLinks R.withLinks (budgetOf (fun name => (tagged X key name).1) turns links N) (budgetOf (fun name => (key name).1) turns links N) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates {rule'} (brief : Brief X index plainly first each) (S : ((Kits.directBatches provider (tagged X key)).linkingByKey (Kits.directLinks provider (tagged X key))).Simulator Unit) :
    (wraps T provider key brief turns).Simulates ((T.under S).linked _) ((T.atop (sealedSimulator (rule := rule') X provider key index S)).linked _) :=
  let old := Kits.Proof.simulates (turns := turns) brief S
  ⟨old.state, old.start, old.answer, fun made files st x shown => by have := old.prove made files st x shown; obtain ⟨name, _ | _⟩ := x <;> cases shown <;> exact this⟩
theorem real_same (brief : Brief X index rule first each) {first' each'} (brief' : Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (sealedLinked T X provider key index endRule) model guard V Z).run h = (realExp (sealedLinked T X provider key index rule) model guard V Z).run h := by
  have v : (wraps T provider key brief' 0).index.evaluate h = (wraps T provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps T provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps T provider key brief' 0) h), v]
  let A r := sealedLinked T X provider key index r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option (BatchOf Asked)) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
theorem ideal_same (rule rule') {r} (S : ((Kits.sealedBatches X provider key index r).linkingByKey (Kits.sealedLinks X provider key index r)).Simulator Unit) (model guard V Z) :
    idealExp R.withLinks (sealedLinked T X provider key index rule) ((T.atop S).linked _) model guard V Z = idealExp R.withLinks (sealedLinked T X provider key index rule') ((T.atop S).linked _) model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
attribute [local irreducible] realExp idealExp in
theorem sealedHides (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any) {S : ((Kits.directBatches provider (tagged X key)).linkingByKey (Kits.directLinks provider (tagged X key))).Simulator Unit} {ζ}
    (below : ZeroKnowledge (withTags X.Tag R).withLinks (directLinked T provider (tagged X key)) (budgetOf (fun name => (tagged X key name).1) turns links N) ((T.under S).linked _) ζ) :
    ZeroKnowledge R.withLinks (sealedLinked T X provider key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((T.atop (sealedSimulator (rule := endRule) X provider key index S)).linked _)
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (wraps T provider key brief turns).zeroKnowledge (carries brief) (simulates (rule' := endRule) brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨InBatches.Proof.near_ruled (fun h e => real_same brief brief' e.symm model guard V Z) near, once⟩
end
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
variable (T Y provider key index) in
abbrev aheadLinked := (T.aheadLinks Y provider key index).argument fun name => (key name).1
variable (T Y provider key index) in
abbrev ownLinked := ((T.ownBatches Y provider key index).linkingByKey (T.ownLinks Y provider key index)).argument fun name => (key name).1
theorem ahead_index : (aheadLinked T Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (aheadKeys Y provider key index made)) := by
  simp only [LinkingByKey.argument, CommitKeys.argument, Batching.argument, sealed, Keyed.Kits.Steps.sealed, Seals.argumentBy, ahead, Outers.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem own_index : (T.own Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (ownKeys Y provider key index made)) := Kits.Proof.own_index
theorem index_eq : (ownLinked T Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key index made)) :=
  (congrArg (OracleAlgorithm.bind · _) (own_index (T := T))).trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
theorem ahead_run (f) : (aheadLinked T Y provider key index).index.run f = .pure (some (aheadKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [ahead_index]; erw [CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
theorem aheadVerify : (aheadLinked T Y provider key index).verify = (Kits.aheadLinked Y provider key index).verify := by
  funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem ownVerify : (ownLinked T Y provider key index).verify = (Kits.ownLinked Y provider key index).verify := by
  funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
variable (T Y provider key index) in
def relays : Relays (aheadLinked T Y provider key index) (ownLinked T Y provider key index) := let old := Kits.Proof.relays Y provider key index
  ⟨old.keys, old.published, old.proof, fun p s => (s.1, (Outers.Own.joined (K := K) p.1.1 p.1.2, Outers.Own.joined (K := K) p.2.1 p.2.2), s.2)⟩
theorem runs (f) : (relays T Y provider key index).Runs f (aheadKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f))) := by
  refine ⟨ahead_run f, ?_, fun model guard => ?_, fun p s name request => ?_⟩
  · rw [index_eq]; erw [CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
  · simp only [Argument.commits, LinkingByKey.argument, Batching.argument, own, Keyed.Kits.Steps.own, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)).trans ((PMF.bind_bind ..).trans (Eq.symm ((congrArg (PMF.map _) (CommitAndProve.run_bind ..)).trans ((PMF.map_bind ..).trans ?_)))))
      exact congrArg _ (funext fun _ => (PMF.pure_map ..).trans (Eq.symm ((PMF.pure_bind ..).trans rfl)))
    · simp only [LinkingByKey.argument, Batching.argument, ownBatches, CommitKeys.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
def relaySimulates (S : (T.aheadLinks Y provider key index).Simulator Unit) : (relays T Y provider key index).Simulates (S.linked _) ((onDigests S).linked _) := let old := Kits.Proof.relaySimulates (back S)
  ⟨old.state, old.start, old.answer, fun p s x shown => by have := old.prove p s x shown; obtain ⟨_, _ | _⟩ := x <;> cases shown <;> exact this⟩
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {model safeguards inner count}
/-- **Zero knowledge**, from that where the verifier holds the index. -/
theorem aheadHides {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider (zero key) index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {ζ} (hidden : ZeroKnowledge (withTags Y.Tag R).withLinks (directLinked T (Y.serving provider) (tagged Y.seals key)) (budgetOf (fun name => (tagged Y.seals key name).1) turns links N) ((T.under (directSimulator _ _ inner count)).linked _) ζ) :
    ZeroKnowledge R.withLinks (aheadLinked T Y provider key index) (budgetOf (fun name => (key name).1) turns links N) ((T.aheadSimulator Y provider key index inner count).linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 :=
  have steady f : ∃ names, (T.belowBatches Y provider key index).argument.index.run f = .pure (some names) := ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_reading ..)).trans (PMF.pure_bind ..))⟩
  CommitKeys.ByKey.zeroKnowledge (O := T.ahead Y provider key index) (check := Y.checkLinkAt) (M := (T.belowBatches Y provider key index).linkingByKey (T.sealedLinks Y.seals _ key index endRule)) steady
      (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedHides (T := T) (X := Y.seals) (provider := Y.serving provider) (key := key) (index := index) short hidden)
theorem ownHides {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {budget} {S : (T.aheadLinks Y provider key index).Simulator Unit} {ζ} (below : ZeroKnowledge R (aheadLinked T Y provider key index) budget (S.linked _) ζ) :
    ZeroKnowledge R (ownLinked T Y provider key index) budget ((onDigests S).linked _) ζ := Relays.zeroKnowledge (X := relays T Y provider key index) (fun f => ⟨_, runs (T := T) f⟩) (relaySimulates S) below
theorem blind : (T.batched Y provider key index model safeguards inner count).simulator.toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [batched, onDigests, back, ownSimulator, aheadSimulator, CommitKeys.simulatorByKey, atop, sealedSimulator, directSimulator, e]
/-- **Games of cheating** don't read the prover. -/
theorem cheats {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} {E : Extractor (Kits.own Y provider key index)} (k : CheatsAtMost (Kits.own Y provider key index) E judge Wrong ε) :
    CheatsAtMost (T.own Y provider key index) ⟨E.model, E.safeguards⟩ judge Wrong ε := fun a b St c p x y =>
  le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) (congrArg (Kits.own Y provider key index).index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl))) (k a b St c p x y)
theorem cheatsLinked {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} {E : Extractor (Kits.ownLinked Y provider key index)} (k : CheatsAtMost (Kits.ownLinked Y provider key index) E judge Wrong ε) :
    CheatsAtMost (ownLinked T Y provider key index) ⟨E.model, E.safeguards⟩ judge Wrong ε := fun a b St c p x y => by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St c p x y)
  unfold Argument.withKeysAndTrace
  rw [index_eq, Kits.Proof.index_eq]
  exact congrArg _ (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem sound {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {β ε} {E : Extractor (Kits.ownLinked Y provider key index)} (k : Binding (Kits.ownLinked Y provider key index) E β ∧ Soundness R (Kits.ownLinked Y provider key index) E ε) :
    Binding (ownLinked T Y provider key index) ⟨E.model, E.safeguards⟩ β ∧ Soundness R (ownLinked T Y provider key index) ⟨E.model, E.safeguards⟩ ε := by
  refine ⟨⟨(cheatsLinked (T := T) k.1.1 :), (cheatsLinked (T := T) k.1.2 :), (cheatsLinked (T := T) k.1.3 :), (cheatsLinked (T := T) k.1.4 :)⟩, ?_⟩
  have e : (ownLinked T Y provider key index).acceptsAll = (Kits.ownLinked Y provider key index).acceptsAll := by funext keys cm cm' ⟨k, c, r, π⟩; simp only [Argument.acceptsAll, ownVerify]; rfl
  unfold Soundness; rw [e]; exact cheatsLinked (T := T) k.2
section
variable (T) in
theorem batchedSound {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {β ε} : let X := (Kits.batched Y provider key index model safeguards inner count).named; let X' := (T.batched Y provider key index model safeguards inner count).named; let kit name := (key name).1
    Binding (X.linking.argument kit) (X.linking.extractor kit X.extractor) β ∧ Soundness R (X.linking.argument kit) (X.linking.extractor kit X.extractor) ε →
    Binding (X'.linking.argument kit) (X'.linking.extractor kit X'.extractor) β ∧ Soundness R (X'.linking.argument kit) (X'.linking.extractor kit X'.extractor) ε := sound
variable (T) in
theorem batchedPlaces {Same ε} : let X := Kits.batched Y provider key index model safeguards inner count; let X' := T.batched Y provider key index model safeguards inner count
    X.batching.SameAtEachPlace X.extractor Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Same ε → X'.batching.SameAtEachPlace X'.extractor Same ε ∧ X'.batching.SameOnLinks X'.linking X'.extractor Same ε :=
  fun k => ⟨(cheats (T := T) k.1 :), (cheats (T := T) k.2 :)⟩
theorem steady (f) : ∃ names, (T.batched Y provider key index model safeguards inner count).argument.index.run f = .pure (some names) := ⟨_, (Kits.Proof.own_run (provider := provider) (key := key) f :)⟩
end
theorem open_eq (P : Y.Made → K.Provider) (w s) : openExp (aheadLinked T Y provider key index) w s = openExp (Keyed.Kits.Steps.top T.toSteps Y P (zero key) index) w s := by
  unfold openExp Argument.withKeys
  rw [ahead_index, Keyed.Kits.Steps.sameIndex, Outers.ByKit.index_eq]
  exact (CommitAndProve.Preprocessing.Proof.bind_assoc ..).trans (Eq.symm ((CommitAndProve.Preprocessing.Proof.bind_assoc ..).trans rfl))
variable (T) in
/-- At each hash function the steps give only what the provider's steps can give. -/
structure Within (P : K.Provider) where
  Begun : T.ModelState → K.Model × P.Randomness → Prop
  Rel : T.State → P.State → Prop
  model : ∀ f w, ∀ a ∈ ((T.commitModel w).run f).support, ∃ st, (a.1, a.2.1, st) ∈ (((Kits.direct P id).commitModel () w).run f).support ∧ Begun a.2.2 st
  safeguards : ∀ f s' st s, Begun s' st → ∀ a ∈ ((T.commitSafeguards s' s).run f).support, ∃ σ, (a.1, a.2.1, σ) ∈ (((Kits.direct P id).commitSafeguards () st s).run f).support ∧ Rel a.2.2 σ
  batch : ∀ f place s' σ l, Rel s' σ → ∀ a ∈ ((T.batch place s' l).run f).support, ∃ τ, (a.1, τ) ∈ (((Kits.directBatches P id).prove (place, 0) σ l).run f).support ∧ Rel a.2 τ
  renew : ∀ f kit n s' σ, Rel s' σ → ∀ a ∈ ((T.renew kit n s').run f).support, ∃ τ, (a.1, a.2.1, τ) ∈ (((Kits.directLinks P id).renew ((), ()) kit n σ).run f).support ∧ Rel a.2.2 τ
open Keyed.Proof.Serving (mem_then mem_done)
variable {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {budget}
theorem proveWithin (within : T.Within (Y.serving provider)) (f pk L H s' σ x) (r : within.Rel s' σ) : let A := Kits.aheadLinked Y provider key index; let B := aheadLinked T Y provider key index
    ∀ a ∈ ((B.prove pk (L, H, s') x).run f).support, ∃ τ, (a.1, a.2.1, a.2.2.1, τ) ∈ ((A.prove pk (L, H, σ) x).run f).support ∧ within.Rel a.2.2.2 τ := fun a m₀ => by
  cases x
  · obtain ⟨b, m₁, e⟩ := mem_then.1 m₀; obtain ⟨c, m₂, e'⟩ := mem_then.1 m₁
    clear m₀ m₁; obtain rfl := mem_done.1 e'; obtain rfl := mem_done.1 e
    obtain ⟨τ, v, r⟩ := within.renew f _ _ _ _ r c m₂
    exact ⟨τ, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_done.2 rfl⟩, r⟩
  · obtain ⟨b, m₁, e⟩ := mem_then.1 m₀; obtain ⟨d, m₁', e''⟩ := mem_then.1 m₁; obtain ⟨c, m₂, u₁⟩ := mem_then.1 m₁'; obtain ⟨π, u₂, e'⟩ := mem_then.1 u₁
    clear m₀ m₁ m₁' u₁; obtain rfl := mem_done.1 e'; obtain rfl := mem_done.1 e''; obtain rfl := mem_done.1 e
    obtain ⟨τ, v, r⟩ := within.batch f _ _ _ _ r c m₂
    exact ⟨τ, mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_then.2 ⟨π, u₂, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, mem_done.2 rfl⟩, r⟩
theorem commitsWithin (within : T.Within (Y.serving provider)) (f ck w s) : let A := Kits.aheadLinked Y provider key index; let B := aheadLinked T Y provider key index
    ∀ a ∈ ((B.commits ck w s).run f).support, ∃ σ, (a.1, a.2.1, a.2.2.1, σ) ∈ ((A.commits ck w s).run f).support ∧ within.Rel a.2.2.2 σ := fun o m₁ => by
  obtain ⟨a, m₂, m₃⟩ := mem_then.1 m₁; obtain ⟨b, m₄, e⟩ := mem_then.1 m₃
  obtain ⟨_, n₁, u₁⟩ := mem_then.1 m₂; obtain ⟨c, n₂, e₁⟩ := mem_then.1 n₁; obtain ⟨π, u₂, e₂⟩ := mem_then.1 u₁
  clear m₁ m₂ m₃ n₁ u₁; obtain rfl := mem_done.1 e₁; obtain rfl := mem_done.1 e₂
  obtain ⟨_, k₁, e₃⟩ := mem_then.1 m₄; obtain ⟨_, k₂, v₁⟩ := mem_then.1 k₁; obtain ⟨x, k₃, e₄⟩ := mem_then.1 k₂; obtain ⟨π', v₂, e₅⟩ := mem_then.1 v₁
  clear m₄ k₁ k₂ v₁; obtain rfl := mem_done.1 e₄; obtain rfl := mem_done.1 e₅; obtain rfl := mem_done.1 e₃; obtain rfl := mem_done.1 e
  obtain ⟨st, v, r⟩ := within.model f w c n₂; obtain ⟨σ, v', r'⟩ := within.safeguards f _ _ s r x k₃
  exact ⟨σ, mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_then.2 ⟨π, u₂, mem_done.2 rfl⟩⟩,
    mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v', mem_done.2 rfl⟩, mem_then.2 ⟨π', v₂, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, mem_done.2 rfl⟩⟩, r'⟩
theorem aheadServes (within : T.Within (Y.serving provider)) (opens : ∀ w s, CommitAndProve.Pr (openExp (aheadLinked T Y provider key index) w s) (fun _ => {some false}) ≤ 0) (k : Completeness R (Kits.aheadLinked Y provider key index) budget 0) :
    Completeness R (aheadLinked T Y provider key index) budget 0 := by
  refine servesWithin (A := Kits.aheadLinked Y provider key index) (verify := (aheadLinked T Y provider key index).verify) (index := (aheadLinked T Y provider key index).index) aheadVerify (fun f => ⟨_, (Kits.Proof.runs f).named, ahead_run f⟩)
    (fun s' σ => s'.1 = σ.1 ∧ s'.2.1 = σ.2.1 ∧ within.Rel s'.2.2 σ.2.2) (fun f ck w s a m => ?_) ?_ opens k
  · obtain ⟨σ, x, r⟩ := commitsWithin within f ck w s a m; exact ⟨_, x, rfl, rfl, r⟩
  rintro f pk ⟨L, H, s'⟩ ⟨_, _, σ⟩ x ⟨⟨⟩, ⟨⟩, r⟩ o m
  obtain ⟨τ, v, r⟩ := proveWithin within f pk L H s' σ x r o m
  exact ⟨_, v, rfl, rfl, r⟩
open KL.Keyed.Kits.Outers.Own (modelOf safeguardOf masterDigest checkModelAt checkSafeguardAt)
open KL.Keyed.Kits.Outers.Own.Proof (eachGiven_iff master_ofFn cut_joined)
attribute [local irreducible] Outers.Own.checkAt Indexed.checkRequest
theorem opens_eq (keeps : ∀ master, K.guardOf (K.keeper master) = master) (f names model guard) :
    ((ownLinked T Y provider key index).opens ((relays T Y provider key index).keys names).1 model guard).run f = ((aheadLinked T Y provider key index).opens names.1 model guard).run f := by
  simp only [Argument.opens, LinkingByKey.argument, Batching.argument, own, Keyed.Kits.Steps.own, Outers.Own.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, master_ofFn]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun x => congrArg (PMF.bind · _) ?_)))
  simp only [CommitKeys.argument, sealed, Keyed.Kits.Steps.sealed, Keyed.Kits.Steps.ahead, Seals.argumentBy, Keyed.Kits.argument, keeps]
theorem ownServes (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness R (aheadLinked T Y provider key index) budget α) : Completeness R (ownLinked T Y provider key index) budget α := by
  refine Relays.completeness below fun f => ⟨_, runs f, opens_eq keeps f _, fun p => ?_⟩
  intro q keys a b
  replace a := Outers.Proof.model_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit q.1.1 (Outers.Own.joined (K := K) p.1.1 p.1.2 kit) = (p.1.1 kit, p.1.2 kit) := cut_joined (a kit).1 (Once.Proof.under_iff.1 (a kit).2).1.2
  have d kit : masterDigest q.2.1 (K.guardOf kit) = (p.2.1 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit q.2.1 (Outers.Own.joined (K := K) p.2.1 p.2.2 kit) = (p.2.1 kit, p.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit : Check.at (endRule.on f) (checkModelAt kit (keys.1.1.2 kit).1 q.1.1 (Outers.Own.joined (K := K) p.1.1 p.1.2 kit)) = some () := by rw [checkModelAt, e]; exact (a kit).2
  have v kit : Check.at (endRule.on f) (checkSafeguardAt kit (keys.1.2.2 kit).1 q.2.1 (Outers.Own.joined (K := K) p.2.1 p.2.2 kit)) = some () := by rw [checkSafeguardAt, e']; exact (b kit).2
  refine ⟨⟨CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact u kit⟩), CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit⟩)⟩, fun name request π yes => ?_⟩
  rw [aheadVerify] at yes; rw [ownVerify]
  exact Kits.Proof.relay_passes f keys.1 (zero key name, _, _) (e _) (e' _) (u _) (v _) _ _ yes
end KL.Keyed.InBatches.Kits.Steps
