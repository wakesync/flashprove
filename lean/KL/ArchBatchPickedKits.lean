-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedKits.lean: batches for kits after given answers: hiding from the service up to the digests, games on digests, and one request at each place. No files are named. After KL/PickedKitsWraps and KL/ArchBatchKitsKeys*. -/
import KL.ArchBatchPickedKeyed
import KL.ArchBatchKitsKeysHides
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve (OracleAlgorithm BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open KL.Picked (Forged FallsByKey madeOwn)
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits
/-- The checks of two unlike requests at one place. -/
def forged {W S : Type} {P : Protocol W S ℕ} (slotted : Slotted P) {batch : Check (Bytes × P.Outcome)} (few : Few batch (4 + 2 ^ 50) Any) {one other : Asked × Own} (place : placeOf one.2 = placeOf other.2) (unlike : ¬one.1.Same other.1) : Forged (2 ^ 51) :=
  ⟨pairCheck P batch one other, few_le (few_pair slotted few ..) (by norm_num), fun _ _ _ _ good run logged => unlike (pair_same slotted good run logged place)⟩
variable {K : Keyed.Kits} {Key : Type} {l : QueryLog}
open Keyed.Kits (Seals Outers)
section
variable {P : K.Provider} {key : Key → K.Place} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {links N : K.Kit → ℕ} {turns count most parts each : ℕ} {inner : K.BySlot} {error : ℝ≥0∞}
open KL.Keyed.InBatches.Kits.Proof.Hides KL.Keyed.InBatches.Proof.Hides KL.Keyed.InBatches.Loop in
/-- Proof.Hides.near, after given answers. -/
theorem nearAt {w s} (V : (Proof.Hides.linked P key).Watcher) (Z : (Proof.Hides.linked P key).Environment) (fair : CommitAndProve.Preprocessing.Fair R.withLinks (Proof.Hides.linked P key) (budgetOf (fun name => (key name).1) turns links N) w s Z) (few : turns ≤ count)
    {T : Service K.slotFace} {real : OracleAlgorithm 256 (Option (Proof.Hides.linked P key).View)}
    (image : ∀ hash, real.run hash = ((T.world.experiment (Proof.Hides.scheduler V Z) (Proof.Hides.watching V Z) count).run hash).map fun u => some (Proof.Hides.rebuilt V Z u))
    {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {t : ℕ}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Told (tells (key name).1) (key name).2 batch)
    (small : count * each ≤ parts) (le : t ≤ most) (bound : ∀ start, (V start).QueryBound t)
    (hides : Hidden l inner.perAsk T (slotLeak (leakOfAll fun kit => leakWithLinks (tells kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count most parts) error) :
    Under l real (idealExp R.withLinks (Proof.Hides.linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z) error := by
  let F := Proof.Hides.rebuilt V Z
  let run : Run K.slotFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits kit · requests)) count most parts) := ⟨Proof.Hides.scheduler V Z, Proof.Hides.watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map (Proof.Hides.reads key).batch = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (members_eq ..)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := each) _ Z (fun v x chosen => ⟨Proof.Hides.fewer Z fair few v x chosen, by
      obtain ⟨name, _ | batch⟩ := x; · exact Nat.zero_le _
      exact (asks_short batch).trans (asked name batch ((fair _ _ chosen).1 batch rfl) ((fair _ _ chosen).2.1 batch rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (small.trans le_self_add), le_rfl⟩
  have once := (hides run).2
  dsimp only at once
  erw [Proof.Hides.ideal_eq V Z fair few fun n b x y => (asked n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  exact hides.under run _ image
variable {X Drawn : Type} {n : ℕ} {first : Det X} {p : Fin (n + 1) → X → K.Provider} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
  (still : ∀ w s i x kit, ((p i x).service w s kit).Still) (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count * each ≤ parts)
  {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop} {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
  (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Told (tells w s (key name).1) (key name).2 batch)
include still within few asked
/-- hidesFromKeys, after given answers. -/
theorem fromKeysAt {plan : KeyPlan K.Turn} (P : K.Provider) (begun : ∀ i x, Keyed.Kits.Begun (p i x) budget draw (outset i x))
    (hides : ∀ w s, Hidden l inner.perAsk (Keyed.Proof.FromKeys.derived first p budget draw outset plan w s) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let T := Steps.fromKeys first p plan; let kit name := (key name).1
    HidesAt l R.withLinks (T.directLinked P key) (budgetOf kit turns links N) ((T.under (directSimulator P key inner count)).linked kit) fun queries => if queries ≤ most then error else 1 := by
  intro T kit w s t V Z fair bound
  have ideal : idealExp R.withLinks (T.directLinked P key) ((T.under (directSimulator P key inner count)).linked kit) w s V Z = idealExp R.withLinks (Proof.Hides.linked P key) ((directSimulator P key inner count).linked kit) w s V Z := by
    simp only [idealExp, Wraps.ideal_loop]
    exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, σ) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ σ) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
  rw [ideal]
  dsimp only; split; swap; · exact Under.one
  exact nearAt (P := P) (key := key) V Z fair few.1 (Proof.FromKeys.real_eq V Z fair few.1 begun (still w s) within) (asked w s) few.2 ‹_› bound (hides w s)
end
namespace Steps
open Keyed.Proof.Sound Indexed.Proof
open KL.Keyed.InBatches.Kits.Proof (brief_of scored)
attribute [local irreducible] endRule
variable {T : Steps K} {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit}
attribute [local irreducible] realExp idealExp in
theorem sealedAt {X : K.Seals} {provider : K.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : ((Kits.directBatches provider (tagged X key)).linkingByKey (Kits.directLinks provider (tagged X key))).Simulator Unit} {ζ}
    (below : HidesAt l (withTags X.Tag R).withLinks (directLinked T provider (tagged X key)) (budgetOf (fun name => (tagged X key name).1) turns links N) ((T.under S).linked _) ζ) :
    HidesAt l R.withLinks (sealedLinked T X provider key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((T.atop (sealedSimulator (rule := endRule) X provider key index S)).linked _)
      fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact Under.ruled (fun h e => real_same brief brief' e.symm model guard V Z) (HidesAt.wraps (X := wraps T provider key brief turns) (carries brief) (simulates (rule' := endRule) brief S) below model guard t V Z fair bound)
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)} {model safeguards count}
theorem aheadAt {n m inner} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider (zero key) index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {ζ} (hidden : HidesAt l (withTags Y.Tag R).withLinks (directLinked T (Y.serving provider) (tagged Y.seals key)) (budgetOf (fun name => (tagged Y.seals key name).1) turns links N) ((T.under (directSimulator _ _ inner count)).linked _) ζ) :
    HidesAt l R.withLinks (aheadLinked T Y provider key index) (budgetOf (fun name => (key name).1) turns links N) ((T.aheadSimulator Y provider key index inner count).linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + stuckAt l + stuckAt l :=
  have steady f : ∃ names, (T.belowBatches Y provider key index).argument.index.run f = .pure (some names) := ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_reading ..)).trans (PMF.pure_bind ..))⟩
  CommitKeys.ByKey.hidesAt (O := T.ahead Y provider key index) (check := Y.checkLinkAt) (M := (T.belowBatches Y provider key index).linkingByKey (T.sealedLinks Y.seals _ key index endRule)) steady
      (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedAt (T := T) (X := Y.seals) (provider := Y.serving provider) (key := key) (index := index) short hidden)
theorem ownAt {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {budget} {S : (T.aheadLinks Y provider key index).Simulator Unit} {ζ} (below : HidesAt l R (aheadLinked T Y provider key index) budget (S.linked _) ζ) :
    HidesAt l R (ownLinked T Y provider key index) budget ((onDigests S).linked _) ζ := HidesAt.relays (X := relays T Y provider key index) (fun f => ⟨_, runs (T := T) f⟩) (relaySimulates S) below
variable (T Y provider key index model safeguards) in
/-- **Steps.batched**, with the simulator of the service for each list of earlier queries. -/
def after (inner : Trace 256 → K.BySlot) (count : ℕ) : BatchedAfter 256 Key K.Model K.Safeguards Asked Unit K.Kit := let X l := T.batched Y provider key index model safeguards (inner l) count
  ⟨T.own Y provider key index, T.ownLinks Y provider key index, T.ownBatches Y provider key index, (X []).extractor, fun l => (X l).simulator⟩
variable {inner : Trace 256 → K.BySlot}
theorem after_blind : (T.after Y provider key index model safeguards inner count).Blind := fun _ => blind (model := model) (safeguards := safeguards)
theorem afterAt {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {budget ζ} (below : HidesAt l R (aheadLinked T Y provider key index) budget ((T.aheadSimulator Y provider key index (inner l) count).linked _) ζ) :
    let X := (T.after Y provider key index model safeguards inner count).named; HidesAt l R (X.linking.argument fun name => (key name).1) budget ((X.simulator l).linked _) ζ := ownAt below
theorem after_plain {n} (plain : index.underRule endRule = index) (few : FewAlg index first Any) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make) :
    Coinless (first + n) (T.after Y provider key index model safeguards inner count).argument.index := (Keyed.Kits.Outers.plain (provider := provider) (key := zero key) plain few once).map _
theorem after_run (f) : (T.after Y provider key index model safeguards inner count).argument.index.run f = .pure (some (Kits.Proof.ownKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) :=
  (Kits.Proof.own_run (provider := provider) (key := key) f :)
theorem after_givesKeys : (T.after Y provider key index model safeguards inner count).argument.GivesKeys := (ownGivesKeys (provider := provider) (key := key) :)
open KL.Keyed.Kits.Outers.Own (modelOf safeguardOf checkAt) in
open KL.Keyed.Kits.Outers.Own.Proof (checkAt_iff) in
/-- **One request at each place.** -/
theorem after_apart (slotted : ∀ kit mode, Slotted ((K.modes kit).at (Y.place kit mode))) (few : ∀ kit mode sealed cs files kept, Few (((Y.outer kit).inner.key mode sealed).batch cs files kept) (2 ^ 50) Any) :
    (T.after Y provider key index model safeguards inner count).Apart Asked.Same (2 ^ 51) := by
  intro vk c c' link shared one other place unlike
  let kit := vk.1.1.1.1; let m := (modelOf kit c shared.1.1).1; let g := (safeguardOf kit c' shared.1.2).1
  refine ⟨forged (slotted _ _) (few_shared (part := K.part kit) (X := (Y.outer kit).inner) (few kit) (vk.1.1.1.2, vk.1.2.1) vk.1.2.2 (m.1, link.elim m.2 (·.1)) (g.1, link.elim g.2 (·.2)) shared.2) place unlike, fun hash => ?_⟩
  intro passes a b
  have k x (yes : passes x) : Check.at (endRule.on hash) (checkAt (scored vk x.1.score) c c' link x.1.request (shared.1, proofFor shared.2 x.2)) = some () := by
    cases link <;> exact isSome_unit.1 ((PMF.mem_support_pure_iff ..).1 ((congrArg (true ∈ PMF.support ·) (run_decides ..)).mp yes)).symm
  exact passes_pair (checkAt_iff.1 (k _ a)).2 (checkAt_iff.1 (k _ b)).2
/-- A key for each score. -/
abbrev byScore {Key Place : Type} (key : Key → Place) (name : Key × ℕ) : Place × ℕ := (key name.1, name.2)
abbrev forScores {Key α : Type} (index : Det (Key → α)) : Det (Key × ℕ → α) := index.bind fun made => .done fun name => made name.1
/-- **A client's steps fall** as those with a key for each score. -/
theorem after_falls {S Sh U V W Z most loud all Ok Alone Other Other' Bad} {R : Relation Key K.Model K.Safeguards Asked Sh} {R' : Relation (Key × ℕ) K.Model K.Safeguards Request Unit}
    (right : ∀ name w s (x : Asked), R'.holds (name, x.score) w s x.request → R.holds name w s x)
    (k : FallsByKey (U := U) (V := V) (W := W) (X := Z) (madeOwn T.toSteps Y provider (byScore key) (forScores index) model safeguards S) R' (fun name => (key name.1).1) most loud all Ok Alone Other Other' Bad) :
    FallsByKey ((T.after Y provider key index model safeguards inner count).one Sh) R (fun name => (key name).1) most loud all Ok Alone Other Other' Bad := by
  let M := madeOwn T.toSteps Y provider (byScore key) (forScores index) model safeguards S; let X := (T.after Y provider key index model safeguards inner count).one Sh
  let down (keys : M.argument.Keys) : X.argument.Keys := (keys.1, fun name => keys.2 (name, 0))
  have e : X.argument.index = M.argument.index.bind fun o => .pure (o.map down) := by
    refine (own_index (T := T)).trans (Eq.symm ((congrArg (OracleAlgorithm.bind · _) KL.Picked.index_own).trans ((CommitAndProve.Preprocessing.Proof.bind_assoc ..).trans ?_)))
    simp only [Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc]; rfl
  obtain ⟨Held, step, keysOf, index', pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, d, kd⟩, f, kf⟩ := k
  let up (x : Key × (M.argument.CommitProof × M.argument.CommitProof) × Option Asked × (X.linking.argument fun name => (key name).1).Proof) : (Key × ℕ) × _ × Option Request × (M.linking.argument fun name => (key name.1).1).Proof := ((x.1, x.2.2.1.elim 0 (·.score)), x.2.1, x.2.2.1.map Asked.request, x.2.2.2)
  refine ⟨Held, step, fun made => (keysOf made).map down, e.trans ((congrArg (OracleAlgorithm.bind · _) index').trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..)), pays, name, few, ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, d, ?_⟩, fun made cm cm' log x => f made cm cm' log (up x), ?_⟩ <;>
    intro hash ok made m keys n <;> obtain ⟨own, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m own u, kb hash ok made m own u, kc hash ok made m own u, kd hash ok made m own u, fun cm cm' log x yes no => by
    have mem : some own ∈ (M.argument.index.run hash).support := by rw [index', CommitAndProve.run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨made, m, (PMF.mem_support_pure_iff ..).2 u.symm⟩
    rw [KL.Picked.index_own] at mem; erw [CommitAndProve.run_bind, run_reading, PMF.pure_bind, Once.Proof.both_eq, through_evaluate_bind] at mem
    have mem := Option.some.inj ((PMF.mem_support_pure_iff ..).1 mem)
    refine kf hash ok made m own u cm cm' log (up x) ?_ fun ⟨w, i, s, j, all⟩ => no ⟨w, i, s, j, ?_⟩
    · subst mem; obtain ⟨_, _, _ | _, _ | ⟨_ | _, _⟩⟩ := x <;> exact yes
    · obtain ⟨_, _, _, _⟩ := x; rintro r ⟨⟩; exact right _ _ _ _ (all _ rfl)]
end Steps
end Kits
end KL.Keyed.InBatches
