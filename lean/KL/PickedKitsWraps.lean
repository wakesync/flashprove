-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsWraps.lean: zero knowledge after given answers, from the kits' service up to the arguments with indexer, commit keys, links by kit and draws from keys. After KL/KeyedKitsHides, KeyedKitsWrap and KeyedGRunKitsKeys*. -/
import KL.PickedByKeyStep
import KL.PickedMore
import KL.KeyedGRunKitsKeysJoined
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
local notation "Det" => DeterministicOracleAlgorithm
variable {l : QueryLog}
open Keyed.Proof.Turns in
theorem hiddenAt {K : Kits} {provider : K.Provider} {Key : Type} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    (starts : Kits.Starts provider budget draw outset) {R : Relation Key K.Model K.Safeguards Request Unit} {links N turns count most parts : ℕ} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches)
    (few : turns * (K.last + 1) ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.Inner} {error}
    (told : ∀ model safeguards name request, R.holds name model safeguards request → R.takes name request → admits model safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells model safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ model safeguards, Hidden l inner (((provider.whole budget draw outset model safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits model safeguards kit · requests)) count most parts) error) :
    HidesAt l R.withLinks (Kits.linking provider key).argument (CommitAndProve.Preprocessing.renewing links N turns) (Kits.simulator provider key inner count).linked
      fun queries => if queries ≤ most then error else 1 := by
  intro model safeguards t V Z fair bound
  dsimp only; split; swap; · exact Under.one
  let run : Run K.wholeFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits model safeguards kit · requests)) count most parts) := ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
      replace found := List.mem_of_getElem? found
      rcases request with _ | request
      · obtain ⟨kit, -, rfl⟩ := List.mem_map.1 found; rfl
      · obtain rfl := List.mem_singleton.1 found
        exact (told _ _ name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1,
    fun _ _ => bounded _ Z (fewer Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  have once := (hides model safeguards run).2
  dsimp only at once
  erw [ideal_eq (leak := trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) V Z fair few.1 (fun _ => ⟨_, PMF.pure_map ..⟩) fun name request a b => ?_, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  · exact (hides model safeguards).under run _ (real_eq V Z fair few.1 starts within)
  obtain ⟨-, reports, e, first⟩ := told model safeguards name request a b
  refine ⟨some (reports.take 1), ?_, fun bits m => congrArg some (first bits m)⟩
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
section
variable {K : Kits} {Key : Type} {first each turns links N : ℕ}
open Indexed.Proof in
theorem Seals.hidesAt {X : K.Seals} {provider : K.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)} {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
    (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : (Kits.linking provider (X.names key)).Simulator Unit} {ζ} (below : HidesAt l R.withLinks (Kits.linking provider (X.names key)).argument (renewing links N turns) S.linked ζ) :
    HidesAt l R'.withLinks (X.linking provider key index).argument (renewing links N turns) (X.simulator provider key index S).linked fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal : idealExp R'.withLinks (X.linking provider key index).argument (X.simulator provider key index S).linked model guard V Z =
      idealExp R'.withLinks (X.linkingBy provider key index plainly).argument (X.simulator provider key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  exact Under.ruled (fun h e => Seals.Proof.real_same (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesAt.wraps (X := Seals.Proof.wraps provider key brief turns) (Seals.Proof.carries brief same) (Seals.Proof.simulates brief S) below model guard t V Z fair bound)
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)}
theorem Outers.hidesAt {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
    {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {S : (Kits.linking (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ} (hidden : HidesAt l R.withLinks (Kits.linking (Y.serving provider) (Y.seals.names key)).argument (renewing links N turns) S.linked ζ) : let O := Y.ahead provider key index
    HidesAt l R'.withLinks O.linking.argument (renewing links N turns) (O.simulator (Y.seals.simulator _ key index S)).linked fun q => ζ (q + (n + 2 * m) + turns * each + first) + stuckAt l + stuckAt l :=
  CommitKeys.hidesAt (O := Y.ahead provider key index) (fun f => ⟨_, Outers.Proof.index_run f⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (Seals.hidesAt (X := Y.seals) (key := key) same short hidden)
theorem Outers.plain {n} (plain : index.underRule endRule = index) (few : FewAlg index first Any) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make) : Coinless (first + n) (Y.ahead provider key index).argument.index :=
  Once.plainKeys (P := Any) (.map (Once.plainReading plain few) _) ((Once.Proof.ruled_bind ..).trans (by rw [once.2]; rfl)) (Indexed.Proof.few_map _ once.1)
end
section
variable {K : Kits} {X Key Drawn : Type} {n : ℕ} {first : Det X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place × ℕ} {plan : KeyPlan K.Turn}
  {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest}
open Keyed.Proof.FromKeys in open AsRun.Proof (bounded marked_all) in open Keyed.Proof.Dealing (reads rebuilt scheduler watching) in
theorem fromKeysAt {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (P : K.Provider)
    (begun : ∀ i x, Begun (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company w s m a r) ∧ AsRun.Proof.Told (tells w s m.1) m.2 a request.bits (company w s m a r) (seating.slot m a r))
    (hides : ∀ w s, Hidden l inner.perAsk (derived first p budget draw outset plan w s) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let T := Steps.fromKeys first p plan seating company; let kitOf name := (key name).1.1
    HidesAt l R.withLinks ((T.byKit P key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((T.under (seatedByKit P key inner seating count)).linked kitOf)
      fun queries => if queries ≤ most then error else 1 := by
  intro T kitOf w s t V Z fair bound
  have ideal : CommitAndProve.Preprocessing.idealExp R.withLinks ((T.byKit P key).argument kitOf) ((T.under (seatedByKit P key inner seating count)).linked kitOf) w s V Z =
      CommitAndProve.Preprocessing.idealExp R.withLinks (Keyed.Proof.ByKit.linked P key) ((seatedByKit P key inner seating count).linked kitOf) w s V Z := by
    simp only [CommitAndProve.Preprocessing.idealExp, CommitAndProve.Preprocessing.Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  dsimp only; split; swap; · exact Under.one
  let F := rebuilt (P := P) (key := key) seating (company w s) V Z
  let run : Run _ (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler (P := P) (key := key) seating (company w s) V Z, watching (P := P) (key := key) seating (company w s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((reads key seating (company w s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (marked_all ..)).mpr (told w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)).1,
    fun _ _ => bounded _ Z (Keyed.Proof.Dealing.fewer (P := P) (key := key) Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  have once := (hides w s run).2
  dsimp only at once
  erw [Keyed.Proof.Dealing.ideal_eq (P := P) (key := key) V Z fair few.1 fun n r a b i l => (told w s n r a b i l).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  exact (hides w s).under run _ (real_eq V Z fair few.1 begun (still w s) within fun n r a b i l => (told w s n r a b i l).2)
theorem derivedAt {A B : Type} {budget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (plan : KeyPlan K.Turn) {w s more a b}
    (few : first.asExperimentStep.QueryBound more) (asks : ∀ i x, ((p i x).whole budget draw (outset i x) w s).AsksAtMost a b 0) {S : ServiceSimulator K.slotFace A B} {leak admits turns q parts ε}
    (zk : Hidden l S (slotService first p budget draw outset w s) leak (Limits.all admits turns q parts) ε) :
    Hidden l S (Keyed.Proof.FromKeys.derived first p budget draw outset plan w s) leak (Limits.all admits turns q parts) (ε + KeyPlan.price (q + l.length + (more + a) + turns * b) turns + stuckAt l) :=
  (zk.derived _ (drawn_asks fun i => asks_behind few (asks i)) (AsRun.Proof.costs (I := K.slotFace) _ plan _ _ _)).underRule
end
namespace Steps
open Keyed.Proof.Sound Indexed.Proof
open Seals.ByKit (budget budgetBelow)
variable {K : Kits} {T : K.Steps} {Key : Type} {first each turns : ℕ} {links N : K.Kit → ℕ}
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)} {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
theorem sealedAt (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : (Kits.byKit provider (X.names key)).Simulator Unit} {ζ} (hidden : HidesAt l R.withLinks (below T X provider key) (budgetBelow X key turns links N) ((T.under S).linked _) ζ) :
    HidesAt l R'.withLinks (above T X provider key index endRule) (budget key turns links N) ((T.atop (X.simulatorByKit provider key index S)).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have c := Seals.ByKit.carries (provider := provider) (key := key) (turns := turns) (links := links) (N := N) brief same; let m := Seals.ByKit.simulates (provider := provider) (key := key) (turns := turns) brief S
  have near := HidesAt.wraps (X := wraps T provider key brief turns) (S := (T.under S).linked _) (S' := (T.atop (X.simulatorByKit provider key index S)).linked _) ⟨c.1, c.2, c.3, c.4⟩ ⟨m.state, m.start, m.answer, fun held p s x shown => by have := m.prove held p s x shown; obtain ⟨name, _ | r⟩ := x <;> cases shown <;> exact this⟩ hidden model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (above T X provider key index endRule) ((T.atop (X.simulatorByKit provider key index S)).linked _) model guard V Z =
      idealExp R'.withLinks (above T X provider key index plainly) ((T.atop (X.simulatorByKit provider key index S)).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]; exact Under.ruled (fun h e => real_same (T := T) (provider := provider) (key := key) brief brief' e.symm model guard V Z) near
end
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)}
theorem hidesAt {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
    {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {S : (Kits.byKit (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ} (hidden : HidesAt l R.withLinks (below T Y.seals (Y.serving provider) key) (budgetBelow Y.seals key turns links N) ((T.under S).linked _) ζ) (E) :
    HidesAt l R'.withLinks (top T Y provider key index) (budget key turns links N) ((T.named Y provider key index E ((Y.ahead provider key index).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit _ key index S))).simulator.linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + stuckAt l + stuckAt l := by
  have k := CommitKeys.ByKey.hidesAt (O := T.ahead Y provider key index) (check := Y.checkLinkAt) (fun f => ⟨_, (Outers.Proof.index_run (X := Y.seals) (provider := Y.serving provider) (key := key) (index := index) f :)⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedAt (X := Y.seals) (key := key) same short hidden)
  have e : (T.ahead Y provider key index).opening = (Y.ahead provider key index).opening := funext fun ⟨_, ⟨_, _⟩, _, _⟩ => rfl
  unfold CommitKeys.simulatorByKey at k; rw [e] at k
  exact k
variable {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {budget} {model safeguards}
theorem ownAt {E S ζ} (below : HidesAt l R (top T Y provider key index) budget ((T.named Y provider key index E S).simulator.linked _) ζ) :
    HidesAt l R (ownTop T Y provider key index) budget ((T.ownNamed Y provider key index model safeguards S).simulator.linked _) ζ := by
  refine HidesAt.relays (S := (T.named Y provider key index E S).simulator.linked _) (fun f => ⟨_, runs f⟩) ⟨(Outers.Own.ByKit.simulates S).state, ?_, fun _ _ _ => ?_, fun _ _ x shown => ?_⟩ below
  · simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp]
    exact (PMF.map_comp ..).trans (congrArg (PMF.map · S.start) (funext fun o => by cases o <;> rfl))
  · simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp]; rfl
  · obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp] <;> first | rfl | exact (PMF.map_comp ..).trans rfl
variable (T Y provider key index model safeguards) in
/-- The simulator of ownNamed over another simulator below. -/
def ownWith (S₀ S : (Outers.Own.linksBelow Y provider key index).Simulator Unit) : (T.ownNamed Y provider key index model safeguards S₀).linking.Simulator Unit := (T.ownNamed Y provider key index model safeguards S).simulator
theorem ownWith_hides {E S₀ S ζ} (below : HidesAt l R (top T Y provider key index) budget ((T.named Y provider key index E S).simulator.linked _) ζ) :
    HidesAt l R ((T.ownNamed Y provider key index model safeguards S₀).linking.argument fun name => (key name).1.1) budget ((T.ownWith Y provider key index model safeguards S₀ S).linked _) ζ := ownAt below
end Steps
end KL.Keyed.Kits
