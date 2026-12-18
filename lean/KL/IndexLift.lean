-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexLift.lean: what the honest side offers with its string: scores, pairs that look alike, one request at a time, links. -/
import KL.IndexLinkRuns
import KL.KeyPlan
import KL.GuardLift
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference
open _root_.KL.Guarded (scoreFrom_iff scoreFrom_lt asks_change)
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W : S.Witnesses} (first : S.Mode) {ε ζ : ℝ≥0∞} (batches queries bitChecks : ℕ)

variable (since : S.model.Weights → ClientRequest → ℕ)
variable (S H W) in
/-- Clients send no class: the service claims each request's score, and colluding clients are told theirs. -/
def scoredTerms : ServiceClaims (S.bitCheckKinds H) :=
  { S.terms H W batches queries bitChecks with
    variants := fun _ prompt => (List.range S.classes).map (· :: prompt)
    claimed := fun _ w mode request => withClass ((S.scoreFrom since w mode request).getD 0) request
    limits := ⟨fun mode requests => ∀ c : ClientRequest → ℕ, (∀ request, c request < S.classes) → W.admits mode (requests.map fun request => withClass (c request) request), batches, queries, bitChecks⟩
    ClientLeak := List (Option ℕ) × List ℕ
    clientLeak := fun _ w batch => PMF.pure ((batch.corrupted.map (S.scoreFrom since w batch.mode), (batch.members.zipIdx.filter (·.1.2)).map (·.2)), ()) }
variable (S H W) in
def scoredService : BitCheckedProofService := Iop.compileBitChecked (T := S.bitCheckKinds H) S.strings S.spun (S.staff H W) (S.lots H) (fun _ _ _ => none) (S.scoredTerms H W batches queries bitChecks since) (S.papers H W)
  { S.bitChecking H W with
    LeakAtBatch := List (Option ℕ) × List ℕ
    leakWithBits := fun s w batch => PMF.pure ((batch.corrupted.map (S.scoreFrom since w batch.mode), (batch.members.zipIdx.filter (·.1.2)).map (·.2)),
      S.reports W (w, s) batch.mode (batch.members.map fun m => withClass ((S.scoreFrom since w batch.mode m.1).getD 0) m.1)) }
variable (S H W) in
def scoredSimulators : (S.scoredService H W batches queries bitChecks since).Simulators :=
  ⟨fun _ => toldClasses ((S.simulators H W first batches queries bitChecks).forClients ()), fun _ => toldClasses (S.forBits H W first)⟩
theorem scored_eq (s w) : (S.scoredService H W batches queries bitChecks since).service s w =
    ((S.bitCheckedService H W batches queries bitChecks).service s w).onRequests ((S.scoredTerms H W batches queries bitChecks since).claimed () w) := by
  have twice {I : Interface} (service : Service I) (f) : service.onRequests f = (service.onRequests fun _ => id).onRequests f := by simp only [Service.onRequests, List.map_id]
  exact twice _ _

variable (yes : S.passes) (small : 0 < S.slots) (plans : H.passes S.toPair) (one : S.Settled) (total : S.Meets H W) (rare : S.Seldom H W S.bareKinds id id first ε)
  (right : S.Rights) (light : ∀ second, S.toils second 32)
include yes small plans one total rare right light
/-- **The service that scores** serves clients and answers bit checks, and hides all but the colluding clients' scores and numbers and the verdicts. -/
theorem scoredServes (some : 0 < S.classes) : ServesFound (S.scoredService H W batches queries bitChecks since) (S.scoredSimulators H W first batches queries bitChecks since) (S.leakError H ε batches (queries + (1 + batches))) := by
  have fit : (S.staff H W).FitFound S.spun := fun mode secrets r tape texts slot le =>
    let f := S.fitsFound H W S.bareKinds id id yes light mode secrets r.1 tape.1 texts slot le; ⟨f.1, f.2, f.3, f.4, f.5⟩
  have complete := staffComplete batches queries bitChecks yes plans one total right
  have same {I : Interface} (view : ServiceView I) : view.onRequests (fun _ => id) = view := by simp [ServiceView.onRequests]
  have keeps w mode requests (h : (S.scoredTerms H W batches queries bitChecks since).limits.admits mode requests) := h (fun request => (S.scoreFrom since w mode request).getD 0) fun _ => scoreFrom_lt since some
  have bits (w : S.model.Weights) (b : VerifiableInference.Batch S.Mode) : ((b.members.map fun m => (withClass ((S.scoreFrom since w b.mode m.1).getD 0) m.1, m.2)).zipIdx.filter (·.1.2)).map
      (fun m => (decide (S.relation w b.mode m.1.1.prompt m.1.1.output), m.2)) = (b.members.zipIdx.filter (·.1.2)).map fun m => ((S.scoreFrom since w b.mode m.1.1).isSome, m.2) := by
    simp only [List.zipIdx_map, List.filter_map, List.map_map]
    exact List.map_congr_left fun _ _ => Prod.ext (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (scoreFrom_iff since))) rfl
  refine ⟨fun s w => ?_, fun s w => ?_, fun s w => ?_, fun s w => ?_⟩ <;> rw [scored_eq]
  · have := HoldsInEveryRun.onRequests (I := (S.bitCheckKinds H).interface ()) (change := fun mode request => withClass ((S.scoreFrom since w mode request).getD 0) request)
      (Iop.Proof.completeFound (T := S.bitCheckKinds H) _ _ (fun _ _ _ => none) _ (S.papers H W) s (complete s w) fit (papersFit batches queries bitChecks)) (keeps w)
    exact fun run hash view seen finds => Eq.mp (congrArg _ (same _)) (this run hash view seen finds)
  · refine classesKeepHiding (I := (S.bitCheckKinds H).interface ()) (S.scoreFrom since w) (hidesFromClients first batches queries bitChecks yes small plans one total rare s w) _ _ (keeps w) fun b => (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
    simpa only [Final.Proof.corrupted_eq, List.map_map, Function.comp_def, Prod.mk.injEq, and_true] using And.intro (congrArg (List.map (·.1)) (bits w b)) (congrArg (List.map (·.2)) (bits w b))
  · have := HoldsInEveryRun.onRequests (I := (S.bitCheckKinds H).interface ()) (change := fun mode request => withClass ((S.scoreFrom since w mode request).getD 0) request)
      (Iop.Proof.bitsReadFound (T := S.bitCheckKinds H) _ _ (fun _ _ _ => none) _ (S.papers H W) s (S.bitChecking H W) (complete s w) fit (bitCheckingFits batches queries bitChecks yes s w)) (keeps w)
    exact fun run hash view seen finds => Eq.mp (congrArg _ (same _)) (this run hash view seen finds)
  · have plain {I : Interface} (service : Service I) : service.showing id = service := Final.Proof.showing_id service
    refine Eq.mp (congrArg (ZeroKnowledgeBy _ · _ _ _) (plain _)) (classesKeepHiding (I := (S.bitCheckKinds H).interface ()) (S.scoreFrom since w)
      (hidesShowing first batches queries bitChecks yes small plans one total rare bitChecks s w) _ _ (keeps w) fun b => congrArg PMF.pure (Prod.ext ?_ (by simp only [List.map_map]; rfl)))
    simpa only [Final.Proof.corrupted_eq, List.map_map, Function.comp_def, Prod.mk.injEq] using And.intro (congrArg (List.map (·.1)) (bits w b)) (congrArg (List.map (·.2)) (bits w b))
/-- **One request at a time**: the honest halves of a commit-and-prove argument, under the rule: no completeness error, and the index is hidden. -/
theorem argues (s mode) (alone : ∀ w prompt output, S.relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]) : let A := ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)
    CommitAndProve.HasCompletenessError (A.relationAt s mode) (A.argumentAt s mode) 0 ∧ CommitAndProve.HasStrongIndexPrivacyWith (A.relationAt s mode) (A.argumentAt s mode)
      ((S.kernel H W first).argumentSimulator id mode (PMF.pure 0)) fun asked made => (if asked ≤ queries ∧ made ≤ batches then S.leakError H ε batches queries + 0 else 1) + 1 / 2 ^ 250 := by
  have fit : (S.staff H W).FitFound S.spun := fun mode secrets r tape texts slot le =>
    let f := S.fitsFound H W S.bareKinds id id yes light mode secrets r.1 tape.1 texts slot le; ⟨f.1, f.2, f.3, f.4, f.5⟩
  have form : (S.kernel H W first).Form W.admits S.toPair.sizes := form_salted _ _ _ _ (S.cladSmall H W S.bareKinds id id first yes small W.admits) (S.cladWithin H W S.bareKinds id id first yes)
  refine ⟨ArgumentSystem.completeness_of _ _ fun w prompt output related hash randomness _ proof made => ?_, private_near endRule_rare (alike_ruled ((S.bitCheckedService H W batches queries bitChecks).system s mode))
    (Iop.Proof.Solo.named (T := S.bitCheckKinds H) (S.lots H) _ (S.terms H W batches queries bitChecks) (S.papers H W) mode (S.manners H W first) (S.evenly H W first)
      ⟨CodeToy.Argument.asksNothing form.draws.1, fun mode => CodeToy.Argument.asksNothing (form.draws.2 mode)⟩ (Iop.Proof.Solo.indexPrivacy (T := S.bitCheckKinds H) (S.lots H) _ (S.terms H W batches queries bitChecks) (S.papers H W) mode (S.manners H W first) (S.evenly H W first) _
      (bounds := ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩)
      (hides_salted _ _ _ _ (S.hides H W S.bareKinds id id first yes plans total rare))
      (unguessable_salted _ _ _ _ (S.noGuess H W S.bareKinds id id first yes plans total _)) (apart_salted _ _ _ _ (S.setApart H W S.bareKinds id id first yes))
      form (fun _ _ => trivial) (fun _ _ => rfl) alone (fun _ w prompt output related shown => by
        erw [tells, PMF.pure_map, PMF.pure_map]
        cases shown
        exacts [rfl, congrArg (fun bit => PMF.pure ([bit], [0])) (decide_eq_true related)]) s
      (fun _ _ _ _ _ _ => le_of_eq (by simp only [statisticalDistance]; exact iSup_eq_bot.2 fun _ => max_eq_bot.2 ⟨tsub_self _, tsub_self _⟩))))⟩
  have := proveFound (T := S.bitCheckKinds H) (S.lots H) (fun _ _ _ => none) (S.papers H W) (staffComplete batches queries bitChecks yes plans one total right s w) fit related (alone _ _ _ related) rfl _ (searchesFind_on hash)
    randomness proof (run_underRule hash _ ▸ made)
  exact (evaluate_underRule ..).trans ((congrArg (fun c => (((S.bitCheckedService H W batches queries bitChecks).system s mode).verify c prompt output proof).evaluate _) (evaluate_underRule ..)).trans this)
omit yes small plans one total rare right light
variable (S H W ε) in
/-- **What the honest side offers**, all parties under the rule on proofs of work, if first attempts are dropped with chance ε. -/
structure Offers (whole : S.Mode → Prop := fun _ => True) : Prop where
  /-- Clients are served and bit checks answered in every run, and each shows only its leak; also if clients send no class. -/
  serves : Serves (ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)) (ruledSimulators (S.simulators H W first batches queries bitChecks)) (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  scored : ∀ since, Serves (ruledBitCheck (S.scoredService H W batches queries bitChecks since)) (ruledSimulators (S.scoredSimulators H W first batches queries bitChecks since))
    (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  /-- The same with all draws hashed from secret roots, at the price of the derivation. -/
  seeded : ∀ since D price, (∀ limits : Limits S.Mode, limits.batches = batches → limits.queries = queries → limits.parts ≤ bitChecks →
      Derivation.Costs (I := (S.bitCheckKinds H).interface ()) D limits S.toPair.sizes.start S.toPair.batchEffort 0 price) →
    Serves (ruledBitCheck (seededBitCheck (S.scoredService H W batches queries bitChecks since) fun _ => D)) ⟨(S.scoredSimulators H W first batches queries bitChecks since).1, (S.scoredSimulators H W first batches queries bitChecks since).2⟩
      (S.leakError H ε batches (queries + (1 + batches)) + price + 1 / 2 ^ 250)
  /-- At any two weights and safeguards, runs look alike to clients that are told the same replies and scores, and with bit checks if the verdicts are the same too;
  to watchers, batches without colluding clients always do. -/
  alike : ∀ since s s' w w', let A := ruledBitCheck (S.scoredService H W batches queries bitChecks since); let shown s w := (A.service s w).showing (A.posted (announced := ())); let limits := { A.limits with parts := 0 }
    let ζ := 2 * (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
    LookAlike (shown s w) (shown s' w') (A.clientLeak () w) (A.clientLeak () w') limits ζ ∧ AlikeToWatchers (shown s w) (shown s' w') limits limits ζ ∧
    LookAlike (A.service s w) (A.service s' w') (A.leakWithBits s w) (A.leakWithBits s' w') A.limits ζ
  /-- One request at a time, at modes that take any: completeness, and privacy of the index. -/
  argues : ∀ s mode, whole mode → let A := ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)
    CommitAndProve.HasCompletenessError (A.relationAt s mode) (A.argumentAt s mode) 0 ∧ CommitAndProve.HasStrongIndexPrivacyWith (A.relationAt s mode) (A.argumentAt s mode)
      ((S.kernel H W first).argumentSimulator id mode (PMF.pure 0)) fun asked made => (if asked ≤ queries ∧ made ≤ batches then S.leakError H ε batches queries + 0 else 1) + 1 / 2 ^ 250
variable (S H W ε) in
/-- **With links**, which renew both copies; all parties under the rule. -/
structure OffersLinks (L : PairLinks) (budget : LinkBudget) : Prop where
  hides : ∀ x, let trees := max S.forest S.atLink.forest; let honest := S.dressed H W first trees; let later := S.later H W L first trees
    ZeroKnowledgeBy ((honest.linkingSimulator later fun _ => none).within budget) (((honest.linkingService later x).within budget).underRule endRule) (leakWithLinks (S.tells W x))
      (Limits.withLinks ⟨W.admits, batches, queries, bitChecks⟩) (S.linkError H ε budget batches queries + 1 / 2 ^ 250)
  scored : ∀ since x, let trees := max S.forest S.atLink.forest; let honest := S.dressed H W first trees; let later := S.later H W L first trees; let labels := S.scores since x.1
    ZeroKnowledgeBy (((honest.linkingSimulator later fun _ => none).within budget).grading labels.toCarrier) ((((honest.linkingService later x).within budget).underRule endRule).grading labels)
      (labels.leak (leakWithLinks (S.tells W x))) (S.scoredTerms H W batches queries bitChecks since).limits.withLinks (S.linkError H ε budget batches queries + 1 / 2 ^ 250)
  alike : ∀ since x x', let trees := max S.forest S.atLink.forest; let honest := S.dressed H W first trees; let later := S.later H W L first trees
    let service x := (((honest.linkingService later x).within budget).underRule endRule).grading (S.scores since x.1); let leak x := (S.scores since x.1).leak (leakWithLinks (S.tells W x))
    LookAlike (service x) (service x') (leak x) (leak x') (S.scoredTerms H W batches queries bitChecks since).limits.withLinks (2 * (S.linkError H ε budget batches queries + 1 / 2 ^ 250))
  serves : ∀ trees number any x mode (r fresh : S.Both H × Salts) (tape : S.Reel H × Salts), r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40 → ∀ requests, W.admits mode requests → ∀ names,
    let hash := endRule.on any; let honest := S.dressed H W first trees; let later := S.later H W L first trees
    let protocol : LinkedProtocol S.model.Weights S.Bare ℕ := ⟨S.firstAt H mode, later.links mode⟩
    let committers := honest.committers mode x r; let prover := later.strategy mode x r fresh tape (System.texts requests)
    let made := (protocol.proveAfter committers ((later.provers mode x r number fresh).map some some) prover names).evaluate hash
    let c := protocol.commitment hash committers
    (∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → (protocol.check false c request.prompt request.output (made i).1).run.evaluate hash = some ()) ∧
    ∃ verdicts : ℕ → ℕ, Check.at hash (protocol.bitCheckLinked protocol.links (c, (made 0).1.1.safeguardCommitment)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range S.slots).map fun slot => (made slot).2) (none, none) (none, none)) = some ((List.range S.slots).map fun i => (i, verdicts i)) ∧
      ∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → S.IsRight mode x.1.1 x.2.1 request.prompt request.output (verdicts i)
  /-- In every run, whatever the order of batches, links and asks, clients are served and bit checks answered; also if clients send no class. -/
  runs : ∀ x, let trees := max S.forest S.atLink.forest; let service := (((S.dressed H W first trees).linkingService (S.later H W L first trees) x).within budget).underRule endRule
    HoldsInEveryRun service (Limits.withLinks ⟨W.admits, batches, queries, bitChecks⟩) (fun hash => S.Shows H W L first trees x budget (endRule.on hash)) ∧ ∀ since, let labels := S.scores since x.1
    HoldsInEveryRun (service.grading labels) (S.scoredTerms H W batches queries bitChecks since).limits.withLinks fun hash view => S.Shows H W L first trees x budget (endRule.on hash) (view.onRequests labels.tag)
  /-- Both with all draws hashed from secret roots, at the price of the derivation. -/
  seeded : ∀ since x D price, let trees := max S.forest S.atLink.forest; let honest := S.dressed H W first trees; let later := S.later H W L first trees; let labels := S.scores since x.1
    let limits := (S.scoredTerms H W batches queries bitChecks since).limits.withLinks; let service := ((((honest.linkingService later x).within budget).grading labels).derived D).underRule endRule
    D.Costs limits S.toPair.sizes.start (S.toPair.batchEffort + S.atLink.toPair.sizes.start) 0 price →
    ZeroKnowledgeBy (((honest.linkingSimulator later fun _ => none).within budget).grading labels.toCarrier) service (labels.leak (leakWithLinks (S.tells W x))) limits (S.linkError H ε budget batches queries + price + 1 / 2 ^ 250) ∧
    HoldsInEveryRun service limits fun hash view => S.Shows H W L first trees x budget (endRule.on hash) (view.onRequests labels.tag)
variable (S H W) in
/-- What hiding and completeness ask: the kernel's yes to the plans, the third debt, and the tails of the sums that first attempts hope to fit. -/
structure Planned (certs : List TailCert) (tails : PairTails) : Prop where
  plans : H.passes S.toPair
  hopes : H.hopeful S.toPair certs tails
  sizes : 0 < S.slots ∧ ∀ second, S.toils second 32
  meets : S.Meets H W
  overflow : Tailed S.toGround certs
variable {certs tails} (h : S.Planned H W certs tails)
include yes one right h
omit one right h in
theorem seeded {since ζ} (k : ServesFound (S.scoredService H W batches queries bitChecks since) (S.scoredSimulators H W first batches queries bitChecks since) ζ) (D price)
    (costs : ∀ limits : Limits S.Mode, limits.batches = batches → limits.queries = queries → limits.parts ≤ bitChecks →
      Derivation.Costs (I := (S.bitCheckKinds H).interface ()) D limits S.toPair.sizes.start S.toPair.batchEffort 0 price) :
    ServesFound (seededBitCheck (S.scoredService H W batches queries bitChecks since) fun _ => D) ⟨(S.scoredSimulators H W first batches queries bitChecks since).1, (S.scoredSimulators H W first batches queries bitChecks since).2⟩
      (ζ + price) := by
  have few s w := asks_change (asksAtMost (H := H) (W := W) first batches queries bitChecks yes s w) ((S.scoredTerms H W batches queries bitChecks since).claimed () w)
  simp only [← scored_eq] at few
  have plain {I : Interface} (s : Service I) {A B} {sim : ServiceSimulator I A B} {leak limits e} : ZeroKnowledgeBy sim (s.showing id) leak limits e ↔ ZeroKnowledgeBy sim s leak limits e := by
    rw [Final.Proof.showing_id]
  refine ⟨fun s w => (derivedViewsAreViews _ D).2 _ (k.complete s w), fun s w => ?_, fun s w => (derivedViewsAreViews _ D).2 _ (k.complete' s w), fun s w => ?_⟩
  · have := (plain (I := (S.bitCheckKinds H).interface ()) _).1 (k.hides s w)
    exact (plain (I := (S.bitCheckKinds H).interface ()) _).2 ((derivedDrawsHide _ D (few s w) (costs _ rfl rfl (Nat.zero_le _))).2 _ _ _ this)
  · exact (derivedDrawsHide _ D (few s w) (costs _ rfl rfl le_rfl)).2 _ _ _ (k.hides' s w)
theorem offers (some : 0 < S.classes) {whole : S.Mode → Prop} (alone : ∀ mode, whole mode → ∀ w prompt output, S.relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]) :
    S.Offers H W first (up tails.count) batches queries bitChecks whole :=
  have rare := S.seldom H W S.bareKinds id id first yes h.plans one h.meets h.hopes h.overflow
  have scored since := scoredServes first batches queries bitChecks since yes h.sizes.1 h.plans one h.meets rare right h.sizes.2 some
  ⟨(servesFound first batches queries bitChecks yes h.sizes.1 h.plans one h.meets rare right h.sizes.2).ruled, fun since => (scored since).ruled, fun since D price costs => (seeded first batches queries bitChecks yes (scored since) D price costs).ruled,
    fun since s s' w w' => by
      have k := (scored since).ruled
      have a := (k.hidesFromClients s w).lookAlike (k.hidesFromClients s' w')
      rw [two_mul]
      exact ⟨a, watchers a fun b b' e e' => congrArg PMF.pure (Prod.ext (Prod.ext ((List.map_eq_nil_iff.2 e).trans (List.map_eq_nil_iff.2 e').symm) (by simp only [nobody e, nobody e'])) rfl),
        (k.hidesWithBits s w).lookAlike (k.hidesWithBits s' w')⟩,
    fun s mode y => argues first batches queries bitChecks yes h.sizes.1 h.plans one h.meets rare right h.sizes.2 s mode (alone mode y)⟩
omit yes one right h in
theorem scores_hide (some : 0 < S.classes) (since w) {P R F A B : Type} {sim : ServiceSimulator ((proofsOnly S.Mode P R).withLinks F) A B} {service leak}
    (zk : ZeroKnowledgeBy sim service leak (Limits.withLinks ⟨W.admits, batches, queries, bitChecks⟩) ζ) :
    ZeroKnowledgeBy (sim.grading (S.scores since w).toCarrier) (service.grading (S.scores since w)) ((S.scores since w).leak leak) (S.scoredTerms H W batches queries bitChecks since).limits.withLinks ζ :=
  Grading.zeroKnowledge (I := (proofsOnly S.Mode P R).withLinks F) (S.scores since w) (limits := Limits.withLinks ⟨W.admits, batches, queries, bitChecks⟩)
    (grading := (S.scoredTerms H W batches queries bitChecks since).limits.withLinks) ⟨rfl, rfl, rfl, fun
    | none, _, y => List.map_eq_nil_iff.2 y
    | .some m, _, y => y (fun request => (S.scoreFrom since w m request).getD 0) fun _ => scoreFrom_lt since some⟩ (fun _ _ _ _ _ => trivial) zk
omit yes one right h in
theorem scores_serve (some : 0 < S.classes) (since w) {P R F : Type} {service : Service ((proofsOnly S.Mode P R).withLinks F)} {property} (k : HoldsInEveryRun service (Limits.withLinks ⟨W.admits, batches, queries, bitChecks⟩) property) :
    HoldsInEveryRun (service.grading (S.scores since w)) (S.scoredTerms H W batches queries bitChecks since).limits.withLinks fun hash view => property hash (view.onRequests (S.scores since w).tag) :=
  have keeps move requests (y : (S.scoredTerms H W batches queries bitChecks since).limits.withLinks.admits move requests) :
      (Limits.withLinks ⟨W.admits, batches, queries, bitChecks⟩).admits move (requests.map ((S.scores since w).tag move)) := match move, y with
    | none, y => List.map_eq_nil_iff.2 y
    | .some m, y => y (fun request => (S.scoreFrom since w m request).getD 0) fun _ => scoreFrom_lt since some
  HoldsInEveryRun.onRequests (I := (proofsOnly S.Mode P R).withLinks F) (S := service) (change := (S.scores since w).tag) k keeps
theorem offersLinks {L tails' budget} (some : 0 < S.classes) (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (light : ∀ second, S.atLink.toils second 32)
    (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) (room : budget.links * L.opens ≤ H.spare) : S.OffersLinks H W first ε batches queries bitChecks L budget :=
  have a := S.seldom H W S.bareKinds id id first yes h.plans one h.meets h.hopes h.overflow
  have b := S.atLink.seldom (S.after H L) (W.atLink S) S.bareKinds id id first (Pair.atLink_passes yes (some_rule h.plans h.meets)) (of_decide_eq_true links).1
    (atLink_settled one) (atLink_meets h.meets) hopes h.overflow
  have c := zeroKnowledgeWithLinks first yes h.sizes.1 h.plans links h.meets ⟨fun x s c => (a.1 x s c).trans rare.1, fun x u => (a.2 x u).trans rare.1⟩
    ⟨fun x s c => (b.1 x s c).trans rare.2, fun x u => (b.2 x u).trans rare.2⟩ budget room batches queries bitChecks
  have all x := servesInRuns first (max S.forest S.atLink.forest) yes h.plans links one h.meets right h.sizes.2 light x budget batches queries bitChecks
  have seeded since (x : S.Secrets) D price costs := And.intro
    (((derivedDrawsHide _ D (asks_change (asksWithLinks first _ yes (Pair.atLink_passes yes (some_rule h.plans h.meets)) x budget) (S.scores since x.1).tag) (price := price) costs).2 _ _ _
      (scores_hide (H := H) batches queries bitChecks some since x.1 (c x))).underRule endRule_rare)
    (Compiler.Proof.underRule_of_found ((derivedViewsAreViews _ D).2 _ (scores_serve (H := H) batches queries bitChecks some since x.1 (all x))) fun _ _ _ => id)
  have all x := Compiler.Proof.underRule_of_found (all x) fun _ _ _ => id
  have c x := (c x).underRule endRule_rare
  have d since (x : S.Secrets) := scores_hide (H := H) batches queries bitChecks some since x.1 (c x)
  ⟨c, d, fun since x x' => by rw [two_mul]; exact (d since x).lookAlike (d since x'),
    fun trees number any => servesWithLinks first trees number yes h.plans links one h.meets right h.sizes.2 light _ (searchesFind_on any),
    fun x => ⟨all x, fun since => scores_serve batches queries bitChecks some since x.1 (all x)⟩, seeded⟩
omit yes one right h
variable {round all : ℚ≥0} (c : S.Vouched round all) {whole} (o : S.Offers H W first ε batches queries bitChecks whole)
include c o
/-- **The bit-checked service is secure**: sound, binding, complete and zero knowledge, for one set of weights. -/
theorem Offers.secure : (ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)).IsSecureWith (ruledExtractors (S.extractors H W batches queries bitChecks)) (ruledSimulators (S.simulators H W first batches queries bitChecks))
    (fun q => Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) q + 1 / 2 ^ 250) (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250) :=
  bitChecked_ruled (isSoundWith batches queries bitChecks c) o.serves
/-- **The commit-and-prove card**, at each safeguard and each mode that takes a request alone. -/
theorem Offers.card (s mode) (alone : whole mode) : let A := ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)
    CommitAndProve.IsZKCPArgWith (A.relationAt s mode) (A.argumentAt s mode) ((A.system s mode).asExtractor (S.extractors H W batches queries bitChecks).weights)
      ((S.kernel H W first).argumentSimulator id mode (PMF.pure 0)) 0 (fun a b => Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) (a + b) + 1 / 2 ^ 250)
      fun asked made => (if asked ≤ queries ∧ made ≤ batches then S.leakError H ε batches queries + 0 else 1) + 1 / 2 ^ 250 :=
  ⟨(o.argues s mode alone).1, ArgumentSystem.indexBindingWith_of_soundForWith _ _ _ _ ((o.secure first batches queries bitChecks c).sound s mode), (o.argues s mode alone).2⟩
/-- **The service that scores is secure** towards clients that try all classes. -/
theorem Offers.secureScored (some : 0 < S.classes) (since) : (ruledBitCheck (S.scoredService H W batches queries bitChecks since)).toProofService.IsSecureWith (S.extractors H W batches queries bitChecks).weights
    (S.scoredSimulators H W first batches queries bitChecks since).forClients (fun q => Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69 + S.classes * 35) q + 1 / 2 ^ 250)
    (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250) := by
  have plain := isSoundWith (H := H) (W := W) batches queries bitChecks c
  have more q : Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) q ≤ Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69 + S.classes * 35) q := by
    generalize S.calls + 69 = n; unfold Errors.compiled Compiler.collisionError; gcongr <;> omega
  have sound : (S.scoredService H W batches queries bitChecks since).toProofService.IsSoundWith (S.extractors H W batches queries bitChecks).weights
      (Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69 + S.classes * 35)) :=
    { claimsAVariant := fun _ _ _ _ => ⟨rfl, rfl, List.mem_map_of_mem (List.mem_range.2 (scoreFrom_lt since some)), fun ⟨_, m, h⟩ => by
        obtain ⟨k, lt, rfl⟩ := List.mem_map.1 m
        exact (scoreFrom_iff since).2 (List.find?_isSome.2 ⟨k, List.mem_rotate.2 lt, decide_eq_true h⟩)⟩
      sound := fun provider mode a b State committer few prover few' => (plain.sound provider mode a b State committer few prover few').trans (more _)
      soundAtEachVariant := fun provider mode => let ⟨s⟩ := serviceRounds (H := H) c mode
        Iop.compile_soundAtEach (T := S.bitCheckKinds H) _ _ _ _ _ provider s (c.regular (S.bitCheckKinds H) id mode) (serviceFew batches queries bitChecks c.passes 69 mode)
          (show S.slots < _ from (of_decide_eq_true c.passes).2.1).le _ S.classes fun _ => by simp [scoredService, scoredTerms]
      binds := fun provider mode a b State committer few prover few' => (plain.binds provider mode a b State committer few prover few').trans (more _) }
  exact { sound_ruled sound with complete := (o.scored since).complete, hidesFromClients := (o.scored since).hidesFromClients }
omit c o in
variable (S H W ε round all whole) in
/-- **One service, one set of weights**: sound, binding, complete and zero knowledge. -/
structure Secure : Prop where
  bitChecked : (ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)).IsSecureWith (ruledExtractors (S.extractors H W batches queries bitChecks)) (ruledSimulators (S.simulators H W first batches queries bitChecks))
    (fun q => Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) q + 1 / 2 ^ 250) (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  /-- The service that scores: secure towards clients; it answers bit checks and hides beside them; also with all draws hashed from one root of 256 bits. -/
  scored : ∀ since, (ruledBitCheck (S.scoredService H W batches queries bitChecks since)).toProofService.IsSecureWith (S.extractors H W batches queries bitChecks).weights
    (S.scoredSimulators H W first batches queries bitChecks since).forClients (fun q => Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69 + S.classes * 35) q + 1 / 2 ^ 250)
    (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  serves : ∀ since, Serves (ruledBitCheck (S.scoredService H W batches queries bitChecks since)) (ruledSimulators (S.scoredSimulators H W first batches queries bitChecks since))
    (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  rooted : ∀ since, Serves (ruledBitCheck (seededBitCheck (S.scoredService H W batches queries bitChecks since) fun _ => .chain (.plain 256) (.refl _) _))
    ⟨(S.scoredSimulators H W first batches queries bitChecks since).1, (S.scoredSimulators H W first batches queries bitChecks since).2⟩
    (S.leakError H ε batches (queries + (1 + batches)) + ((queries + S.toPair.sizes.start + batches * S.toPair.batchEffort : ℕ) / 2 ^ 256 + 1 / 2 ^ 256) + 1 / 2 ^ 250)
  /-- The same under any key schedule (KL/KeyPlan): a fresh seed for each batch, and its key hashed from seed, lasting keys, requests and plan. -/
  keyed : ∀ since (K : KeyPlan ((S.bitCheckKinds H).interface ()).Call), Serves (ruledBitCheck (seededBitCheck (S.scoredService H W batches queries bitChecks since) fun _ => K.derivation))
    ⟨(S.scoredSimulators H W first batches queries bitChecks since).1, (S.scoredSimulators H W first batches queries bitChecks since).2⟩
    (S.leakError H ε batches (queries + (1 + batches)) + KeyPlan.price (queries + S.toPair.sizes.start + batches * S.toPair.batchEffort) batches + 1 / 2 ^ 250)
  /-- One request at a time: the commit-and-prove card. -/
  card : ∀ s mode, whole mode → let A := ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)
    CommitAndProve.IsZKCPArgWith (A.relationAt s mode) (A.argumentAt s mode) ((A.system s mode).asExtractor (S.extractors H W batches queries bitChecks).weights)
      ((S.kernel H W first).argumentSimulator id mode (PMF.pure 0)) 0 (fun a b => Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) (a + b) + 1 / 2 ^ 250)
      fun asked made => (if asked ≤ queries ∧ made ≤ batches then S.leakError H ε batches queries + 0 else 1) + 1 / 2 ^ 250
theorem Offers.closed (some : 0 < S.classes) {whole' : S.Mode → Prop} (le : ∀ mode, whole' mode → whole mode) : S.Secure H W first ε batches queries bitChecks round all whole' :=
  ⟨o.secure first _ _ _ c, o.secureScored first _ _ _ c some, o.scored, fun since => o.seeded since _ _ fun limits a b _ =>
    ⟨0, _, .inl ⟨(aChainFromOneRoot ((S.bitCheckKinds H).interface ()) (.plain 256) (.refl _)).2.1 _, le_of_eq (by rw [← a, ← b]; rfl)⟩⟩,
    fun since K => o.seeded since _ _ fun limits a b _ => a ▸ b ▸ K.costs limits _ _, fun s mode a => o.card first _ _ _ c s mode (le mode a)⟩
omit c o
variable (S H W ε round all) in
/-- **The same with links**: one service that renews its copies, one set of weights. Proofs bring links or none. -/
structure SecureLinks (L : PairLinks) (budget : LinkBudget) : Prop extends S.OffersLinks H W first ε batches queries bitChecks L budget where
  /-- A yes gives the relation, also at any class that a client tries, and the commitment binds. -/
  sound : ∀ s mode, let A := S.bitCheckedService H W batches queries bitChecks; let e := (S.extractors H W batches queries bitChecks).weights
    let system := (Iop.withLinks (A.system s mode) (Iop.Family.verifyWithLinks (T := S.bitCheckKinds H) S.strings S.spun mode)).underRule endRule
    let error q := Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69 + S.classes * 35) q + 1 / 2 ^ 250
    SoundForWith system e (S.relation · mode) error ∧ SoundAtEachWith system e (S.relation · mode) (fun prompt => (List.range S.classes).map (· :: prompt)) error ∧ BindsWith system e error
  /-- Verdicts are right behind the full and the light check, and the safeguard's commitment binds. -/
  verdicts : ∀ mode, let e := S.extractors H W batches queries bitChecks; let error q := Errors.compiled ⟨up round, up all, up strung⟩ (S.calls + 69) q + 1 / 2 ^ 250
    (∀ light, VerdictsSound (((Iop.Family.bitCheckWithLinks (T := S.bitCheckKinds H) S.strings S.spun mode light).trying ([·])).underRule endRule) e.weights e.safeguard (fun w s => S.IsRight mode w.1 s.1) error) ∧
    Binds ((ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)).commitSafeguard mode) e.safeguard error
  keyed : ∀ since x (K : KeyPlan _), let trees := max S.forest S.atLink.forest; let honest := S.dressed H W first trees; let later := S.later H W L first trees; let labels := S.scores since x.1
    let limits := (S.scoredTerms H W batches queries bitChecks since).limits.withLinks; let service := ((((honest.linkingService later x).within budget).grading labels).derived K.derivation).underRule endRule
    ZeroKnowledgeBy (((honest.linkingSimulator later fun _ => none).within budget).grading labels.toCarrier) service (labels.leak (leakWithLinks (S.tells W x))) limits
      (S.linkError H ε budget batches queries + KeyPlan.price (queries + S.toPair.sizes.start + batches * (S.toPair.batchEffort + S.atLink.toPair.sizes.start)) batches + 1 / 2 ^ 250) ∧
    HoldsInEveryRun service limits fun hash view => S.Shows H W L first trees x budget (endRule.on hash) (view.onRequests labels.tag)
end KL.Spun
