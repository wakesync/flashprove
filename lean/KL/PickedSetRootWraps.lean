-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetRootWraps.lean: the steps of KL/PickedRootWraps for simulators that follow the oracle. -/
import KL.PickedSetRootSetters
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
open CommitAndProve (OracleAlgorithm)
local notation "Det" => DeterministicOracleAlgorithm
variable {l : QueryLog}
section
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {M : LinkingByKey A Group} {T : Prover M} {group : Key → Group}
  {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget : Budget Key (Option Request)} (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {S : CommitAndProve.Oracle 256 → M.Simulator Shown} {ζ}
  (below : HidesBy l R (T.linking.argument group) budget (fun f => (T.simulator (S f)).linked group) ζ)
include steady below
open CommitKeys in
theorem CommitKeys.proverBy (O : CommitKeys L) (check) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any) : let U := O.prover T check
    HidesBy l R (U.linking.argument group) budget (fun f => (U.simulator (O.simulatorByKey check (S f))).linked group) fun t => ζ (t + (first + 2 * each)) + stuckAt l := by
  intro U
  let old := ByKey.lifts O M check group Indexed.Proof.plainly; let X : Lifts (T.linking.argument group) (U.linking.argument group) := ⟨old.opening, id, id⟩; let m f := ByKey.simulates (O := O) (check := check) (group := group) (S f)
  refine HidesBy.lifts (X := X) (S := fun f => (T.simulator (S f)).linked group) (fun f e => ?_) (fun start => Indexed.Proof.few_of (Q := Any) ?_)
    (fun f => ⟨id, (m f).start, (m f).answer, fun _ x shown => Eq.trans (by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> rfl) (PMF.map_id _).symm⟩) below
  · obtain ⟨names, k⟩ := steady f; have r := ByKey.runs (O := O) (M := M) (check := check) (group := group) (rule := Indexed.Proof.plainly) e.symm k
    refine ⟨_, _, r.1, r.2, r.3, fun model guard => ?_, fun s key request => Eq.trans (by cases request <;> rfl) (PMF.map_id _).symm⟩
    have k s : (X.opening s).evaluate f = _ := ByKey.opening_eq (O := O) (M := M) (check := check) (group := group) Indexed.Proof.plainly s
    simp only [k, show Indexed.Proof.plainly.on f = endRule.on f from e.symm]
    simp only [U, Argument.commits, LinkingByKey.argument, Prover.argument, prover, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, Indexed.Proof.run_reading]
    rfl
  simp only [X, old, ByKey.lifts, Indexed.Proof.plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
open Pins in
theorem Pins.proverBy (P : Pins L) (read : M.Link × M.LinkProof → P.Link) (g : Group) : let U := P.prover T read; HidesBy l R (U.linking.argument group) budget (fun f => (U.simulator (P.simulatorByKey read (S f))).linked group) ζ :=
  let P' : Pins (A := T.argument) ⟨M.Link, M.LinkProof, fun keys => T.renew keys g 0, fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ :=
    ⟨P.Pinned, P.CommitProof, P.VerifierKey, P.Brought, P.Link, P.ofModel, P.ofSafeguards, P.asModel, P.asSafeguards, P.showModel, P.showSafeguards, P.checkModel, P.checkSafeguards, P.key, P.brought, fun _ => read, P.check⟩
  (HidesBy.relays (X := ByKey.relays P' T.linking read group) (fun f => let ⟨_, k⟩ := steady f; ⟨_, ByKey.runs k⟩) (fun f => ByKey.simulates (T.simulator (S f))) below :)
end
namespace Kits.Root
variable {K : Kits} {T : K.Root} {Key : Type}
open Keyed.Proof.Turns.Rooted in open Keyed.Proof.Turns (bounded) in
theorem hiddenBy {provider : T.Provider} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset more}
    (starts : Kits.Root.Starts provider budget draw outset more) {R : Relation Key T.Rows K.Safeguards Request Unit} {links N turns count most parts : ℕ} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches)
    (few : turns * (K.last + 1) ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {Q : Star.Program (K.wholeFace.also T.Files) (Option (List Bool × List ℕ)) (Option (List ℕ))} {error} (sure : ∀ w s kit b, ∃ x, tells w s kit b = .pure x)
    (told : ∀ rows safeguards name request, R.holds name rows safeguards request → R.takes name request → admits rows safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells rows safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ rows safeguards, Given.Close l (Q.simulatorFrom (l.lookup ·)) (((provider.whole budget draw outset more rows safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells rows safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits rows safeguards kit · requests)) count most parts) error) :
    HidesBy l R.withLinks (Kits.Root.linking provider key).argument (renewing links N turns) (fun f => (unlogged provider key (Q.at f) count).linked) fun queries => if queries ≤ most then error else 1 := by
  intro model safeguards t V Z fair bound
  dsimp only; split; swap; · exact Below.one
  let run : Run (K.wholeFace.also T.Files) (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits model safeguards kit · requests)) count most parts) := ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((Keyed.Proof.Turns.reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
      replace found := List.mem_of_getElem? found
      rcases request with _ | request
      · obtain ⟨kit, -, rfl⟩ := List.mem_map.1 found; rfl
      · obtain rfl := List.mem_singleton.1 found
        exact (told _ _ name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1,
    fun _ _ => bounded _ Z (fewer Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  erw [funext fun f => passing_eq (inner := Q.at f) (leak := trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) V Z fair few.1 (fun _ => ⟨_, PMF.pure_map ..⟩) fun name request a b => ?_]
  · simp only [passing_experiment]
    exact (hides model safeguards).below (sure_trimmed fun b => sure_links (sure _ _ _) _) run _ (real_eq V Z fair few.1 starts within)
  obtain ⟨-, reports, e, first⟩ := told model safeguards name request a b
  refine ⟨some (reports.take 1), ?_, fun bits m => congrArg some (first bits m)⟩
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
section
open Keyed.Proof.ByKit (kitOf)
open AsRun.Proof (bounded marked_all)
open Keyed.Proof.Dealing (leak)
open Keyed.Proof.DealingRooted (rooted rebuilt scheduler watching fewer passing_eq)
variable {X Drawn : Type} {n : ℕ} {first : Det X} {D : T.Several X n} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset more} {seating : Seating K.Place}
  {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {Q : Star.Program T.slotFace (Option (List Bool × List ℕ)) (Option (List ℕ))} {R : Relation Key T.Rows K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ}
  (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count ≤ parts) {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
  {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {error : ℝ≥0∞} (sure : ∀ w s kit b, ∃ x, tells w s kit b = .pure x)
  (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
    ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company (D.weights w) s m a r) ∧ AsRun.Proof.Told (tells w s m.1) m.2 a request.bits (company (D.weights w) s m a r) (seating.slot m a r))
include within few sure told
open Keyed.Proof.DealingRooted (below linked real_eq) in
theorem dealingBy (starts : ∀ i x, Kits.Root.Starts ((D.one i).at x) budget draw (outset i x) (more i x))
    (hides : ∀ w s, Given.Close l (Q.perAsk.simulatorFrom (l.lookup ·)) (below first D budget draw outset more w s) (leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let P := Keyed.Proof.DealingRooted.whole first D seating company
    HidesBy l R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (links kit) (N kit) turns) (fun f => (seatedUnlogged P key (Q.at f) seating count).linked (kitOf key)) fun queries => if queries ≤ most then error else 1 := by
  intro P w s t V Z fair bound
  dsimp only; split; swap; · exact Below.one
  let F := rebuilt seating (company (D.weights w) s) V Z
  let run : Run T.slotFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler seating (company (D.weights w) s) V Z, watching seating (company (D.weights w) s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((rooted T key seating (company (D.weights w) s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (marked_all ..)).mpr (told w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)).1,
    fun _ _ => bounded _ Z (fewer Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  erw [funext fun f => passing_eq (inner := Q.at f) V Z fair few.1 fun n r a b i l => (told w s n r a b i l).2]
  simp only [passing_experiment]
  exact (hides w s).below (fun b => let ⟨_, e⟩ := sure_links (sure w s b.mode.1) ⟨b.mode.2, b.members⟩; ⟨_, (congrArg (PMF.map _) e).trans (PMF.pure_map ..)⟩) run _ (real_eq V Z fair few.1 starts within fun n r a b i l => (told w s n r a b i l).2)
open Keyed.Proof.RootKeys (derived real_eq) in
theorem fromKeysBy {plan : KeyPlan K.Turn} (P : T.Provider) (begun : ∀ i x, Begun ((D.one i).at x) budget draw (outset i x) (more i x)) (still : ∀ w s i x kit, ((D.kits i x).service w s kit).Still)
    (hides : ∀ w s, Given.Close l (Q.perAsk.simulatorFrom (l.lookup ·)) (derived first D budget draw outset more plan w s) (leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let U := D.fromKeys first plan seating company P key
    HidesBy l R.withLinks (U.linking.argument (kitOf key)) (byGroup (kitOf key) turns fun kit => renewing (links kit) (N kit) turns) (fun f => (U.simulator (seatedUnlogged P key (Q.at f) seating count)).linked (kitOf key)) fun queries => if queries ≤ most then error else 1 := by
  intro U w s t V Z fair bound
  rw [funext fun f => Prover.sameIdeal ..]
  dsimp only; split; swap; · exact Below.one
  let F := rebuilt (P := P) (key := key) seating (company (D.weights w) s) V Z
  let run : Run T.slotFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler (P := P) (key := key) seating (company (D.weights w) s) V Z, watching (P := P) (key := key) seating (company (D.weights w) s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((rooted T key seating (company (D.weights w) s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (marked_all ..)).mpr (told w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)).1,
    fun _ _ => bounded _ Z (fewer (P := P) (key := key) Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  erw [funext fun f => passing_eq (inner := Q.at f) (P := P) (key := key) V Z fair few.1 fun n r a b i l => (told w s n r a b i l).2]
  simp only [passing_experiment]
  exact (hides w s).below (fun b => let ⟨_, e⟩ := sure_links (sure w s b.mode.1) ⟨b.mode.2, b.members⟩; ⟨_, (congrArg (PMF.map _) e).trans (PMF.pure_map ..)⟩) run _ (real_eq V Z fair few.1 begun (still _ s) within fun n r a b i l => (told w s n r a b i l).2)
omit within few sure told in
theorem derivedBy {A B : Type} (plan : KeyPlan K.Turn) {w s c a b} (few : first.asExperimentStep.QueryBound c) (asks : ∀ i x, (((D.one i).at x).whole budget draw (outset i x) (more i x) w s).AsksAtMost a b 0) {S : ServiceSimulator T.slotFace A B} {leak admits turns q parts ε}
    (zk : Given.Close l S (slotService D first budget draw outset more w s) leak (Limits.all admits turns q parts) ε) :
    Given.Close l S (Keyed.Proof.RootKeys.derived first D budget draw outset more plan w s) leak (Limits.all admits turns q parts) (ε + KeyPlan.price (q + l.length + (c + a) + turns * b) turns + stuckAt l) :=
  (zk.derived _ (drawn_asks fun i => asks_behind (P := D.one i) few (asks i)) (AsRun.Proof.costs (I := T.slotFace) _ plan _ _ _)).underRule
end
open Indexed.Proof
open Seals.ByKit (budget budgetBelow)
variable {first each turns : ℕ}
section
variable {X : K.Seals} {provider : T.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)} {R : Relation (Key × X.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any) {ζ : ℕ → ℝ≥0∞}
include same short
theorem sealsBy {links N} {S : CommitAndProve.Oracle 256 → (linking provider (X.names key)).Simulator Unit} (below : HidesBy l R.withLinks (linking provider (X.names key)).argument (renewing links N turns) (S · |>.linked) ζ) :
    HidesBy l R'.withLinks (sealedLinking provider X key index).argument (renewing links N turns) (fun f => (sealedSimulator provider X key index (S f)).linked) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal f : idealExp R'.withLinks (sealedLinking provider X key index).argument (sealedSimulator provider X key index (S f)).linked model guard V Z =
      idealExp R'.withLinks (sealedLinkingBy provider X key index plainly).argument (sealedSimulator provider X key index (S f)).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]
  exact Below.ruled (fun h e => Proof.real_same (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesBy.wraps (X := Proof.wraps provider key brief turns) (Proof.carries brief same) (fun f => Proof.simulates brief (S f)) below model guard t V Z fair bound)
variable {links N : K.Kit → ℕ} {S : CommitAndProve.Oracle 256 → (byKit provider (X.names key)).Simulator Unit}
theorem ByKit.sealsBy (hidden : HidesBy l R.withLinks (ByKit.below X provider key) (budgetBelow X key turns links N) (S · |>.linked _) ζ) :
    HidesBy l R'.withLinks (ByKit.above X provider key index endRule) (budget key turns links N) (fun f => (simulatorByKit provider X key index (S f)).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal f : idealExp R'.withLinks (ByKit.above X provider key index endRule) ((simulatorByKit provider X key index (S f)).linked _) model guard V Z =
      idealExp R'.withLinks (ByKit.above X provider key index plainly) ((simulatorByKit provider X key index (S f)).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]
  exact Below.ruled (fun h e => ByKit.real_same (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesBy.wraps (X := ByKit.wraps provider key brief turns) (ByKit.carries brief same) (fun f => ByKit.simulates brief (S f)) hidden model guard t V Z fair bound)
attribute [local irreducible] Below in
theorem Proved.sealsBy {U : Prover (byKit provider (X.names key))} (hidden : HidesBy l R.withLinks (Proved.below U) (budgetBelow X key turns links N) (fun f => (U.simulator (S f)).linked _) ζ) :
    HidesBy l R'.withLinks (Proved.above index U endRule) (budget key turns links N) (fun f => ((sealedProver U index endRule).simulator (simulatorByKit provider X key index (S f))).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have c := ByKit.carries (provider := provider) (key := key) (turns := turns) (links := links) (N := N) brief same; let m f := ByKit.simulates (provider := provider) (key := key) (turns := turns) brief (S f)
  have near := HidesBy.wraps (X := Proved.wraps U brief turns) (S := fun f => (U.simulator (S f)).linked _) (S' := fun f => ((sealedProver U index plainly).simulator (simulatorByKit provider X key index (S f))).linked _) ⟨c.1, c.2, c.3, c.4⟩
    (fun f => ⟨(m f).state, (m f).start, (m f).answer, fun held p s x shown => by have := (m f).prove held p s x shown; obtain ⟨name, _ | r⟩ := x <;> cases shown <;> exact this⟩) hidden model guard t V Z fair bound
  have ideal f : idealExp R'.withLinks (Proved.above index U endRule) (((sealedProver U index endRule).simulator (simulatorByKit provider X key index (S f))).linked _) model guard V Z =
      idealExp R'.withLinks (Proved.above index U plainly) (((sealedProver U index plainly).simulator (simulatorByKit provider X key index (S f))).linked _) model guard V Z := by
    have a r V Z := Prover.sameIdeal (T := sealedProver U index r) (group := fun name => (key name).1.1) (R := R'.withLinks) (simulatorByKit provider X key index (S f)) model guard V Z
    have b : idealExp R'.withLinks (ByKit.above X provider key index endRule) ((simulatorByKit provider X key index (S f)).linked _) model guard V Z = idealExp R'.withLinks (ByKit.above X provider key index plainly) ((simulatorByKit provider X key index (S f)).linked _) model guard V Z := by
      simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
    exact (a endRule V Z).trans (b.trans (a plainly V Z).symm)
  have real h (e : endRule.on h = h) := Proved.real_same (T := U) brief brief' (h := h) e.symm model guard V Z
  have k := Below.ruled real near
  rw [← funext ideal] at k; exact k
end
variable {Y : K.Outers} {compare : Twinned Y} {P : T.Providers Y.Made} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {n m : ℕ}
variable {R : Relation (Key × Y.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
  (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
  (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {ζ : ℕ → ℝ≥0∞}
include makes pastes
include same short
local notation "ζ'" => fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + stuckAt l + stuckAt l
theorem onceBy {links N} {S : CommitAndProve.Oracle 256 → (linking (P.behind Y.make) (Y.seals.names key)).Simulator Unit} (below : HidesBy l R.withLinks (linking (P.behind Y.make) (Y.seals.names key)).argument (renewing links N turns) (S · |>.linked) ζ) : let O := ahead compare P key index
    HidesBy l R'.withLinks O.linking.argument (renewing links N turns) (fun f => (O.simulator (sealedSimulator _ Y.seals key index (S f))).linked) ζ' :=
  CommitKeys.hidesBy (O := ahead compare P key index) (fun h => ⟨_, Held.index_run h⟩) (pastesFew makes pastes) (sealsBy same short below)
variable {links N : K.Kit → ℕ} {S : CommitAndProve.Oracle 256 → (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit}
theorem pinnedBy (hidden : HidesBy l R.withLinks (ByKit.below Y.seals (P.behind Y.make) key) (budgetBelow Y.seals key turns links N) (S · |>.linked _) ζ) :
    HidesBy l R'.withLinks (((pins compare P key index).byKey (onceByKit compare P key index) id).argument fun name => (key name).1.1) (budget key turns links N) (fun f => (pinnedWith compare P key index (S f)).linked _) ζ' := by
  have a := CommitKeys.ByKey.hidesBy (O := ahead compare P key index) (check := checkLinkAt) (fun h => ⟨_, Held.index_run h⟩) (pastesFew makes pastes) (ByKit.sealsBy same short hidden)
  exact HidesBy.relays (X := Pins.ByKey.relays (pins compare P key index) (onceByKit compare P key index) id _) (fun f => ⟨_, Pins.ByKey.runs (Served.steady f)⟩) (fun _ => Pins.ByKey.simulates _) a
theorem provedBy {U : Prover (byKit (P.behind Y.make) (Y.seals.names key))} (hidden : HidesBy l R.withLinks (Proved.below U) (budgetBelow Y.seals key turns links N) (fun f => (U.simulator (S f)).linked _) ζ) :
    let X := pinnedProver compare index U
    HidesBy l R'.withLinks (X.linking.argument fun name => (key name).1.1) (budget key turns links N) (fun f => (X.simulator (pinnedWith compare P key index (S f))).linked _) ζ' :=
  let O := ahead compare P key index
  Pins.proverBy (M := onceByKit compare P key index) (T := O.prover (sealedProver U index endRule) checkLinkAt) (fun f => ⟨_, Served.steady f⟩)
    (CommitKeys.proverBy (T := sealedProver U index endRule) (fun h => ⟨_, Held.index_run h⟩) (Proved.sealsBy same short hidden) O checkLinkAt (pastesFew makes pastes)) (pins compare P key index) id 0
end Kits.Root
end KL.Keyed
