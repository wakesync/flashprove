-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardLift.lean: further statements on the bit-checked service: pairs look alike, one request at a time, and clients that send no class. -/
import KL.GuardTail
import KL.GuardLinkWork
import KL.GuardSeeds
import KL.Scored
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Guarded
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {S : Guarded p} {H : PairPlans} {W : S.Witnesses} (first : S.Mode) {ε ζ : ℝ≥0∞} (batches queries bitChecks : ℕ)

variable (S) in
/-- The first class at which the request is in the relation, the classes being tried in a turn that starts where the weights and the request say. -/
def scoreFrom (since : S.model.Weights → ClientRequest → ℕ) (w : S.model.Weights) (mode : S.Mode) (request : ClientRequest) : Option ℕ :=
  ((List.range S.classes).rotate (since w request)).find? fun c => S.relation w mode (c :: request.prompt) request.output
variable (since : S.model.Weights → ClientRequest → ℕ)
theorem scoreFrom_iff {w mode request} : S.relation w mode ((S.scoreFrom since w mode request).getD 0 :: request.prompt) request.output ↔ (S.scoreFrom since w mode request).isSome :=
  ⟨fun h => List.find?_isSome.2 ⟨_, List.mem_rotate.2 (List.mem_range.2 (of_decide_eq_true h.2.1).2.1), decide_eq_true h⟩,
    fun h => let ⟨_, e⟩ := Option.isSome_iff_exists.1 h; by rw [e]; exact of_decide_eq_true (List.find?_some (p := fun c => decide (S.relation w mode (c :: request.prompt) request.output)) e)⟩
theorem scoreFrom_lt (some : 0 < S.classes) {w mode request} : (S.scoreFrom since w mode request).getD 0 < S.classes := by
  cases e : S.scoreFrom since w mode request
  exacts [some, List.mem_range.1 (List.mem_rotate.1 (List.mem_of_find?_eq_some e))]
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
def scoredService : BitCheckedProofService := Iop.compileBitChecked (T := S.bitCheckKinds H) S.bitChecked S.laid (S.staff H W) (S.lots H) (fun _ _ _ => none) (S.scoredTerms H W batches queries bitChecks since) (S.papers H W)
  { S.bitChecking H W with
    LeakAtBatch := List (Option ℕ) × List ℕ
    leakWithBits := fun s w batch => PMF.pure ((batch.corrupted.map (S.scoreFrom since w batch.mode), (batch.members.zipIdx.filter (·.1.2)).map (·.2)),
      S.reports W (w, s) batch.mode (batch.members.map fun m => withClass ((S.scoreFrom since w batch.mode m.1).getD 0) m.1)) }
variable (S H W) in
def scoredSimulators : (S.scoredService H W batches queries bitChecks since).Simulators :=
  ⟨fun _ => toldClasses ((S.simulators H W first batches queries bitChecks).forClients ()), fun _ => toldClasses (S.forBits H W first)⟩

variable [S.Fed] (yes : S.passes) (small : 0 < S.slots) (plans : H.passes S.toPair) (one : S.Settled) (total : S.Meets H W) (rare : S.Seldom H W S.bareKinds id id first true ε)
  (right : S.Rights) (light : ∀ second, S.toils second 32)
include yes small plans one total rare right light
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
/-- The score of a request, written in front of its prompt. -/
def scores (since : S.model.Weights → ClientRequest → ℕ) (w : S.model.Weights) : Labels (Option S.Mode) (Option ℕ) :=
  { write := fun _ c => withClass (c.getD 0), unwrite := fun _ request => { request with prompt := request.prompt.tail }, Clean := fun _ _ => True
    unwrite_write := fun _ _ _ _ _ => rfl, label := fun mode request => mode.bind (S.scoreFrom since w · request) }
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
    let protocol : LinkedProtocol S.model.Weights S.safe.Weights ℕ := ⟨S.firstAt H mode, later.links mode⟩
    let committers := honest.committers mode x r; let prover := later.strategy mode x r fresh tape (System.texts requests)
    let made := (protocol.proveAfter committers ((later.provers mode x r number fresh).map some some) prover names).evaluate hash
    let c := protocol.commitment hash committers
    (∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → (protocol.check false c request.prompt request.output (made i).1).run.evaluate hash = some ()) ∧
    ∃ verdicts : ℕ → ℕ, Check.at hash (protocol.bitCheckLinked protocol.links (c, (made 0).1.1.safeguardCommitment)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range S.slots).map fun slot => (made slot).2) (none, none) (none, none)) = some ((List.range S.slots).map fun i => (i, verdicts i)) ∧
      ∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → S.IsRight mode x.1.1 x.2.1 request.prompt request.output (verdicts i)
variable {certs tails}
include yes one right
omit yes one right in
theorem asks_change {I : Interface} {service : Service I} {a b c} (h : service.AsksAtMost a b c) (f) : (service.onRequests f).AsksAtMost a b c :=
  let ⟨R, x, y, z⟩ := h; ⟨R, x, y, fun u v => ⟨fun mode _ => (z u v).1 mode _, (z u v).2⟩⟩
omit yes one right
variable {round all : ℚ≥0} {whole} (o : S.Offers H W first ε batches queries bitChecks whole)
include o
omit o in
variable (S H W ε round all whole) in
/-- **One service, one set of weights**: sound, binding, complete and zero knowledge. -/
structure Secure : Prop where
  bitChecked : (ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)).IsSecureWith (ruledExtractors (S.extractors H W batches queries bitChecks)) (ruledSimulators (S.simulators H W first batches queries bitChecks))
    (fun q => Errors.compiled ⟨up round, up all, 0⟩ (S.asks + 69) q + 1 / 2 ^ 250) (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  /-- The service that scores: secure towards clients; it answers bit checks and hides beside them; also with all draws hashed from one root of 256 bits. -/
  scored : ∀ since, (ruledBitCheck (S.scoredService H W batches queries bitChecks since)).toProofService.IsSecureWith (S.extractors H W batches queries bitChecks).weights
    (S.scoredSimulators H W first batches queries bitChecks since).forClients (fun q => Errors.compiled ⟨up round, up all, 0⟩ (S.asks + 69 + S.classes * 35) q + 1 / 2 ^ 250)
    (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  serves : ∀ since, Serves (ruledBitCheck (S.scoredService H W batches queries bitChecks since)) (ruledSimulators (S.scoredSimulators H W first batches queries bitChecks since))
    (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  rooted : ∀ since, Serves (ruledBitCheck (seededBitCheck (S.scoredService H W batches queries bitChecks since) fun _ => .chain (.plain 256) (.refl _) _))
    ⟨(S.scoredSimulators H W first batches queries bitChecks since).1, (S.scoredSimulators H W first batches queries bitChecks since).2⟩
    (S.leakError H ε batches (queries + (1 + batches)) + ((queries + S.toPair.sizes.start + batches * S.toPair.batchEffort : ℕ) / 2 ^ 256 + 1 / 2 ^ 256) + 1 / 2 ^ 250)
  /-- One request at a time: the commit-and-prove card. -/
  card : ∀ s mode, whole mode → let A := ruledBitCheck (S.bitCheckedService H W batches queries bitChecks)
    CommitAndProve.IsZKCPArgWith (A.relationAt s mode) (A.argumentAt s mode) ((A.system s mode).asExtractor (S.extractors H W batches queries bitChecks).weights)
      ((S.kernel H W first).argumentSimulator id mode (PMF.pure 0)) 0 (fun a b => Errors.compiled ⟨up round, up all, 0⟩ (S.asks + 69) (a + b) + 1 / 2 ^ 250)
      fun asked made => (if asked ≤ queries ∧ made ≤ batches then S.leakError H ε batches queries + 0 else 1) + 1 / 2 ^ 250
end KL.Guarded
