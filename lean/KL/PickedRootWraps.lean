-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootWraps.lean: zero knowledge after given answers, from the service of kits under a root up to the arguments with indexer, commit keys, pins, links by kit and draws from keys. After KL/KeyedRootHides, KeyedRootWrap, KeyedRootByKitWrap, KeyedRootRunHides, KeyedRootKeysHides and KeyedProver. -/
import KL.PickedKitsWraps
import KL.KeyedRootKeysTree
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open CommitAndProve (OracleAlgorithm)
local notation "Det" => DeterministicOracleAlgorithm
variable {l : QueryLog}
section
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {M : LinkingByKey A Group} {T : Prover M} {group : Key → Group}
  {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget : Budget Key (Option Request)} (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {S : M.Simulator Shown} {ζ}
  (below : HidesAt l R (T.linking.argument group) budget ((T.simulator S).linked group) ζ)
include steady below
open CommitKeys in
theorem CommitKeys.proverAt (O : CommitKeys L) (check) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any) : let U := O.prover T check
    HidesAt l R (U.linking.argument group) budget ((U.simulator (O.simulatorByKey check S)).linked group) fun t => ζ (t + (first + 2 * each)) + stuckAt l := by
  intro U
  let old := ByKey.lifts O M check group Indexed.Proof.plainly; let X : Lifts (T.linking.argument group) (U.linking.argument group) := ⟨old.opening, id, id⟩; let m := ByKey.simulates (O := O) (check := check) (group := group) S
  refine HidesAt.lifts (X := X) (S := (T.simulator S).linked group) (fun f e => ?_) (fun start => Indexed.Proof.few_of (Q := Any) ?_)
    ⟨id, m.start, m.answer, fun _ x shown => Eq.trans (by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> rfl) (PMF.map_id _).symm⟩ below
  · obtain ⟨names, k⟩ := steady f; have r := ByKey.runs (O := O) (M := M) (check := check) (group := group) (rule := Indexed.Proof.plainly) e.symm k
    refine ⟨_, _, r.1, r.2, r.3, fun model guard => ?_, fun s key request => Eq.trans (by cases request <;> rfl) (PMF.map_id _).symm⟩
    have k s : (X.opening s).evaluate f = _ := ByKey.opening_eq (O := O) (M := M) (check := check) (group := group) Indexed.Proof.plainly s
    simp only [k, show Indexed.Proof.plainly.on f = endRule.on f from e.symm]
    simp only [U, Argument.commits, LinkingByKey.argument, Prover.argument, prover, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, Indexed.Proof.run_reading]
    rfl
  simp only [X, old, ByKey.lifts, Indexed.Proof.plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
open Pins in
theorem Pins.proverAt (P : Pins L) (read : M.Link × M.LinkProof → P.Link) (g : Group) : let U := P.prover T read; HidesAt l R (U.linking.argument group) budget ((U.simulator (P.simulatorByKey read S)).linked group) ζ :=
  let P' : Pins (A := T.argument) ⟨M.Link, M.LinkProof, fun keys => T.renew keys g 0, fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ :=
    ⟨P.Pinned, P.CommitProof, P.VerifierKey, P.Brought, P.Link, P.ofModel, P.ofSafeguards, P.asModel, P.asSafeguards, P.showModel, P.showSafeguards, P.checkModel, P.checkSafeguards, P.key, P.brought, fun _ => read, P.check⟩
  (HidesAt.relays (X := ByKey.relays P' T.linking read group) (fun f => let ⟨_, k⟩ := steady f; ⟨_, ByKey.runs k⟩) (ByKey.simulates (T.simulator S)) below :)
end
namespace Kits.Root
variable {K : Kits} {T : K.Root} {Key : Type}
open Keyed.Proof.Turns.Rooted in open Keyed.Proof.Turns (bounded) in
theorem hiddenAt {provider : T.Provider} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset more}
    (starts : Kits.Root.Starts provider budget draw outset more) {R : Relation Key T.Rows K.Safeguards Request Unit} {links N turns count most parts : ℕ} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches)
    (few : turns * (K.last + 1) ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : T.Inner} {error}
    (told : ∀ rows safeguards name request, R.holds name rows safeguards request → R.takes name request → admits rows safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells rows safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ rows safeguards, Hidden l inner (((provider.whole budget draw outset more rows safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells rows safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits rows safeguards kit · requests)) count most parts) error) :
    HidesAt l R.withLinks (Kits.Root.linking provider key).argument (renewing links N turns) (Kits.Root.simulator provider key inner count).linked fun queries => if queries ≤ most then error else 1 := by
  intro model safeguards t V Z fair bound
  dsimp only; split; swap; · exact Under.one
  let run : Run (K.wholeFace.also T.Files) (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits model safeguards kit · requests)) count most parts) := ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((Keyed.Proof.Turns.reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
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
open Keyed.Proof.ByKit (kitOf)
open AsRun.Proof (bounded marked_all)
open Keyed.Proof.Dealing (leak)
open Keyed.Proof.DealingRooted (rooted rebuilt scheduler watching fewer ideal_eq)
variable {X Drawn : Type} {n : ℕ} {first : Det X} {D : T.Several X n} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset more} {seating : Seating K.Place}
  {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {inner : T.BySlot} {R : Relation Key T.Rows K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ}
  (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
  {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {error : ℝ≥0∞}
  (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
    ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company (D.weights w) s m a r) ∧ AsRun.Proof.Told (tells w s m.1) m.2 a request.bits (company (D.weights w) s m a r) (seating.slot m a r))
include within few told
open Keyed.Proof.DealingRooted (below linked real_eq) in
theorem dealingAt (starts : ∀ i x, Kits.Root.Starts ((D.one i).at x) budget draw (outset i x) (more i x))
    (hides : ∀ w s, Hidden l inner.perAsk (below first D budget draw outset more w s) (leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let P := Keyed.Proof.DealingRooted.whole first D seating company
    HidesAt l R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (links kit) (N kit) turns) ((seatedByKit P key inner seating count).linked (kitOf key)) fun queries => if queries ≤ most then error else 1 := by
  intro P w s t V Z fair bound
  dsimp only; split; swap; · exact Under.one
  let F := rebuilt seating (company (D.weights w) s) V Z
  let run : Run T.slotFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler seating (company (D.weights w) s) V Z, watching seating (company (D.weights w) s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((rooted T key seating (company (D.weights w) s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (marked_all ..)).mpr (told w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)).1,
    fun _ _ => bounded _ Z (fewer Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  have once := (hides w s run).2
  dsimp only at once
  erw [ideal_eq V Z fair few.1 fun n r a b i l => (told w s n r a b i l).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  exact (hides w s).under run _ (real_eq V Z fair few.1 starts within fun n r a b i l => (told w s n r a b i l).2)
open Keyed.Proof.RootKeys (derived real_eq) in
theorem fromKeysAt {plan : KeyPlan K.Turn} (P : T.Provider) (begun : ∀ i x, Begun ((D.one i).at x) budget draw (outset i x) (more i x)) (still : ∀ w s i x kit, ((D.kits i x).service w s kit).Still)
    (hides : ∀ w s, Hidden l inner.perAsk (derived first D budget draw outset more plan w s) (leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let U := D.fromKeys first plan seating company P key
    HidesAt l R.withLinks (U.linking.argument (kitOf key)) (byGroup (kitOf key) turns fun kit => renewing (links kit) (N kit) turns) ((U.simulator (seatedByKit P key inner seating count)).linked (kitOf key)) fun queries => if queries ≤ most then error else 1 := by
  intro U w s t V Z fair bound
  rw [Prover.sameIdeal]
  dsimp only; split; swap; · exact Under.one
  let F := rebuilt (P := P) (key := key) seating (company (D.weights w) s) V Z
  let run : Run T.slotFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler (P := P) (key := key) seating (company (D.weights w) s) V Z, watching (P := P) (key := key) seating (company (D.weights w) s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((rooted T key seating (company (D.weights w) s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (marked_all ..)).mpr (told w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)).1,
    fun _ _ => bounded _ Z (fewer (P := P) (key := key) Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  have once := (hides w s run).2
  dsimp only at once
  erw [ideal_eq (P := P) (key := key) V Z fair few.1 fun n r a b i l => (told w s n r a b i l).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  exact (hides w s).under run _ (real_eq V Z fair few.1 begun (still _ s) within fun n r a b i l => (told w s n r a b i l).2)
omit within few told in
theorem derivedAt {A B : Type} (plan : KeyPlan K.Turn) {w s c a b} (few : first.asExperimentStep.QueryBound c) (asks : ∀ i x, (((D.one i).at x).whole budget draw (outset i x) (more i x) w s).AsksAtMost a b 0) {S : ServiceSimulator T.slotFace A B} {leak admits turns q parts ε}
    (zk : Hidden l S (slotService D first budget draw outset more w s) leak (Limits.all admits turns q parts) ε) :
    Hidden l S (Keyed.Proof.RootKeys.derived first D budget draw outset more plan w s) leak (Limits.all admits turns q parts) (ε + KeyPlan.price (q + l.length + (c + a) + turns * b) turns + stuckAt l) :=
  (zk.derived _ (drawn_asks fun i => asks_behind (P := D.one i) few (asks i)) (AsRun.Proof.costs (I := T.slotFace) _ plan _ _ _)).underRule
end
open Indexed.Proof
open Seals.ByKit (budget budgetBelow)
variable {first each turns : ℕ}
section
variable {X : K.Seals} {provider : T.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)} {R : Relation (Key × X.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any) {ζ : ℕ → ℝ≥0∞}
include same short
theorem sealedAt {links N} {S : (linking provider (X.names key)).Simulator Unit} (below : HidesAt l R.withLinks (linking provider (X.names key)).argument (renewing links N turns) S.linked ζ) :
    HidesAt l R'.withLinks (sealedLinking provider X key index).argument (renewing links N turns) (sealedSimulator provider X key index S).linked fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal : idealExp R'.withLinks (sealedLinking provider X key index).argument (sealedSimulator provider X key index S).linked model guard V Z =
      idealExp R'.withLinks (sealedLinkingBy provider X key index plainly).argument (sealedSimulator provider X key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  exact Under.ruled (fun h e => Proof.real_same (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesAt.wraps (X := Proof.wraps provider key brief turns) (Proof.carries brief same) (Proof.simulates brief S) below model guard t V Z fair bound)
variable {links N : K.Kit → ℕ} {S : (byKit provider (X.names key)).Simulator Unit}
theorem ByKit.sealedAt (hidden : HidesAt l R.withLinks (ByKit.below X provider key) (budgetBelow X key turns links N) (S.linked _) ζ) :
    HidesAt l R'.withLinks (ByKit.above X provider key index endRule) (budget key turns links N) ((simulatorByKit provider X key index S).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal : idealExp R'.withLinks (ByKit.above X provider key index endRule) ((simulatorByKit provider X key index S).linked _) model guard V Z =
      idealExp R'.withLinks (ByKit.above X provider key index plainly) ((simulatorByKit provider X key index S).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  exact Under.ruled (fun h e => ByKit.real_same (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesAt.wraps (X := ByKit.wraps provider key brief turns) (ByKit.carries brief same) (ByKit.simulates brief S) hidden model guard t V Z fair bound)
theorem Proved.sealedAt {U : Prover (byKit provider (X.names key))} (hidden : HidesAt l R.withLinks (Proved.below U) (budgetBelow X key turns links N) ((U.simulator S).linked _) ζ) :
    HidesAt l R'.withLinks (Proved.above index U endRule) (budget key turns links N) (((sealedProver U index endRule).simulator (simulatorByKit provider X key index S)).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have c := ByKit.carries (provider := provider) (key := key) (turns := turns) (links := links) (N := N) brief same; let m := ByKit.simulates (provider := provider) (key := key) (turns := turns) brief S
  have near := HidesAt.wraps (X := Proved.wraps U brief turns) (S := (U.simulator S).linked _) (S' := ((sealedProver U index plainly).simulator (simulatorByKit provider X key index S)).linked _) ⟨c.1, c.2, c.3, c.4⟩
    ⟨m.state, m.start, m.answer, fun held p s x shown => by have := m.prove held p s x shown; obtain ⟨name, _ | r⟩ := x <;> cases shown <;> exact this⟩ hidden model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (Proved.above index U endRule) (((sealedProver U index endRule).simulator (simulatorByKit provider X key index S)).linked _) model guard V Z =
      idealExp R'.withLinks (Proved.above index U plainly) (((sealedProver U index plainly).simulator (simulatorByKit provider X key index S)).linked _) model guard V Z := by
    have a r V Z := Prover.sameIdeal (T := sealedProver U index r) (group := fun name => (key name).1.1) (R := R'.withLinks) (simulatorByKit provider X key index S) model guard V Z
    have b : idealExp R'.withLinks (ByKit.above X provider key index endRule) ((simulatorByKit provider X key index S).linked _) model guard V Z = idealExp R'.withLinks (ByKit.above X provider key index plainly) ((simulatorByKit provider X key index S).linked _) model guard V Z := by
      simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
    exact (a endRule V Z).trans (b.trans (a plainly V Z).symm)
  have real h (e : endRule.on h = h) := Proved.real_same (T := U) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; exact Under.ruled real near
end
variable {Y : K.Outers} {compare : Twinned Y} {P : T.Providers Y.Made} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {n m : ℕ}
theorem plain (plain : index.underRule endRule = index) (few : FewAlg index first Any) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make) : Coinless (first + n) (ahead compare P key index).argument.index :=
  Once.plainKeys (P := Any) (.map (Once.plainReading plain few) _) ((Once.Proof.ruled_bind ..).trans (by rw [once.2]; rfl)) (Indexed.Proof.few_map _ once.1)
variable {R : Relation (Key × Y.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
  (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
  (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {ζ : ℕ → ℝ≥0∞}
include makes pastes
theorem pastesFew : let O := ahead compare P key index; FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + (K.last + 1) * m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + (K.last + 1) * m) Any :=
  FewAlg.bind makes (fun x _ => ⟨fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).1 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..),
    fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).2 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..)⟩) le_rfl
include same short
local notation "ζ'" => fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + stuckAt l + stuckAt l
theorem onceAt {links N inner count} (rows safeguards) (below : let Q := P.behind Y.make; HidesAt l R.withLinks (linking Q (Y.seals.names key)).argument (renewing links N turns) (simulator Q _ inner count).linked ζ) :
    let own := namedOnce compare P key index rows safeguards inner count; HidesAt l R'.withLinks own.linking.argument (renewing links N turns) own.simulator.linked ζ' :=
  CommitKeys.hidesAt (O := ahead compare P key index) (fun h => ⟨_, Held.index_run h⟩) (pastesFew makes pastes) (sealedAt same short below)
variable {links N : K.Kit → ℕ} {S : (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit} (rows safeguards)
theorem pinnedAt (hidden : HidesAt l R.withLinks (ByKit.below Y.seals (P.behind Y.make) key) (budgetBelow Y.seals key turns links N) (S.linked _) ζ) : let X := pinnedByKit compare P key index rows safeguards S
    HidesAt l R'.withLinks (X.linking.argument fun name => (key name).1.1) (budget key turns links N) (X.simulator.linked _) ζ' := by
  have a := CommitKeys.ByKey.hidesAt (O := ahead compare P key index) (check := checkLinkAt) (fun h => ⟨_, Held.index_run h⟩) (pastesFew makes pastes) (ByKit.sealedAt same short hidden)
  exact HidesAt.relays (X := Pins.ByKey.relays (pins compare P key index) (onceByKit compare P key index) id _) (fun f => ⟨_, Pins.ByKey.runs (Served.steady f)⟩) (Pins.ByKey.simulates _) a
theorem provedAt {U : Prover (byKit (P.behind Y.make) (Y.seals.names key))} (hidden : HidesAt l R.withLinks (Proved.below U) (budgetBelow Y.seals key turns links N) ((U.simulator S).linked _) ζ) :
    let X := (pinnedByKit compare P key index rows safeguards S).provedBy (pinnedProver compare index U)
    HidesAt l R'.withLinks (X.linking.argument fun name => (key name).1.1) (budget key turns links N) (X.simulator.linked _) ζ' :=
  let O := ahead compare P key index
  Pins.proverAt (M := onceByKit compare P key index) (T := O.prover (sealedProver U index endRule) checkLinkAt) (fun f => ⟨_, Served.steady f⟩)
    (CommitKeys.proverAt (T := sealedProver U index endRule) (fun h => ⟨_, Held.index_run h⟩) (Proved.sealedAt same short hidden) O checkLinkAt (pastesFew makes pastes)) (pins compare P key index) id 0
end Kits.Root
end KL.Keyed
