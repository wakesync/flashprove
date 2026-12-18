-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceServe.lean: statements 4 to 6 for one setup, for files as served and the verifier under keys for the batch and for the one-time files. After KL/FinalKeyedServe. -/
import KL.OnceStamp
import KL.OnceSpun
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
section
variable {setup : Setup} (step : Stamping Seal setup.Places) {P : Type} (kept : step.Made → List ProofFiles → P)
/-- **What a provider adds** behind the first step: the openings of the one-time indexes in the first files, the batch's seal at the start, its tag in each batch, its openings and all seals in each batch's file. -/
abbrev Setup.addingBehind := setup.kernel.behind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (Proof.facts setup).2.1.some step.stamp kept
abbrev Setup.addingBehindLinked := setup.kernel.behindLinked (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (Proof.facts setup).2.1.some step.stamp kept
namespace Provider
variable (provider : Provider setup) (budget : LinkBudget)
section
variable {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
def bareBehind : Service ((proofsOnly (setup.Places × Tag) (List ProofFiles) ℕ).also step.Made) :=
  .after step.run fun made => (provider.taggedUnder (step.bytes made) routine.tables setup.kernel.forest).service (weights, safeguard)
def bareRenewingBehind : Service ((turnsAt (setup.Places × Tag)).also step.Made) := .after step.run fun made =>
  ((provider.taggedUnder (step.bytes made) routine.tables provider.trees).linkingService (provider.renewingUnder (step.bytes made) routine.tables provider.trees) (weights, safeguard)).within budget
/-- The first step, then the provers under its bytes, on one copy and with renewals. The start shows what is kept of the step's result. -/
def aloneBehind : Service { keyedBatches setup.Places with Published := P } :=
  ((provider.bareBehind step routine).recast (Setup.addingBehind step kept)).onRequests fun _ member => withClass ((provider.score weights member).getD 0) member
def renewingBehind : Service { keyedTurns setup.Places with Published := P } :=
  ((provider.bareRenewingBehind step budget routine).recast (Setup.addingBehindLinked step kept)).grading (setup.kernel.scores provider.firstClass weights)
end
def bareSimulatorBehind : ServiceSimulator ((proofsOnly (setup.Places × Tag) (List ProofFiles) ℕ).also step.Made) (List Bool × List ℕ) (List ℕ) :=
  .after step.run fun made table => (provider.taggedUnder (step.bytes made) provider.tables setup.kernel.forest).simulator table
/-- The simulators run the first step and add the same, on their own answers. -/
def simulatorBehind : ServiceSimulator { keyedBatches setup.Places with Published := P } (List (Option ℕ) × List ℕ) (List ℕ) := toldClasses ((Setup.addingBehind step kept).simulator (provider.bareSimulatorBehind step))
def simulatorWithLinksBehind : ServiceSimulator { keyedTurns setup.Places with Published := P } (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  ((Setup.addingBehindLinked step kept).simulator (ServiceSimulator.after step.run fun made table =>
    ((provider.taggedUnder (step.bytes made) provider.tables provider.trees).linkingSimulator (provider.renewingUnder (step.bytes made) provider.tables provider.trees) table).within budget)).grading
    { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }
end Provider
end
namespace Provider
variable {setup : Setup} (provider : Provider setup)
section
variable {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
def onceAlone : Service (keyedBatches setup.Places) := provider.aloneBehind setup.stamping (fun _ => id) routine
def onceRenewing (budget : LinkBudget) : Service (keyedTurns setup.Places) := provider.renewingBehind setup.stamping (fun _ => id) budget routine
/-- **The service under keys**, on one copy and with renewals. It first makes the indexes of the one-time programs. -/
def onceService : Service (keyedBatches setup.Places) := (provider.onceAlone routine).underRule endRule
def onceServiceWithLinks (budget : LinkBudget) : Service (keyedTurns setup.Places) := (provider.onceRenewing routine budget).underRule endRule
end
def onceSimulator : ServiceSimulator (keyedBatches setup.Places) (List (Option ℕ) × List ℕ) (List ℕ) := provider.simulatorBehind setup.stamping fun _ => id
def onceSimulatorForClients : ServiceSimulator (keyedBatches setup.Places) (List (Option ℕ) × List ℕ) Unit := provider.onceSimulator.toldThrough (fun _ => id) fun _ => []
def onceSimulatorWithLinks (budget : LinkBudget) : ServiceSimulator (keyedTurns setup.Places) (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := provider.simulatorWithLinksBehind setup.stamping (fun _ => id) budget
def onceSimulatorForClientsWithLinks (budget : LinkBudget) : ServiceSimulator (keyedTurns setup.Places) (List (Option ℕ) × Option (List Bool × List ℕ)) Unit :=
  (provider.onceSimulatorWithLinks budget).toldThrough (fun _ => id) fun _ => none
variable (budget : LinkBudget) (safeguard : setup.Safeguard) (weights : setup.Weights) (hash : Hash)
omit provider in
def onceReadings (commitments : Commitment × Commitment) (shared : setup.KeyedProof) (evidence : List Bytes) : ℕ → Option (setup.Places × ℕ) := (setup.onceBitCheck.read commitments (setup.onceBitCheck.shared shared) evidence).evaluate hash
/-- The request has a score, the proof is accepted at it, and the bit check of the batch reads the request's verdict off its slot. -/
def OnceProved (commitments : Commitment × Commitment) (member : ClientRequest) (slot : ℕ) (proof shared : setup.KeyedProof) (evidence : List Bytes) (reports : List ℕ) : Prop :=
  ∃ scoreClass ∈ provider.score weights member, let prompt := scoreClass :: member.prompt
    (setup.onceVerify commitments.1 prompt member.output proof).evaluate hash = true ∧ (setup.onceBitCheck.check commitments prompt member.output proof).evaluate hash = true ∧
    setup.onceBitCheck.shared proof = setup.onceBitCheck.shared shared ∧ ∃ reading ∈ onceReadings hash commitments shared evidence (setup.onceBitCheck.slot proof), setup.IsKeyedReading weights safeguard prompt member.output reading ∧
      setup.onceBitCheck.slot proof = slot ∧ setup.outer.OpensAt hash commitments (setup.onceBitCheck.shared proof) evidence slot reading.2 ∧ ∃ report ∈ reports[slot]?, setup.IsVerdict weights safeguard prompt member.output report
/-- An ask gets the openings of all slots, which can be read; under Service.withBits the service makes this ask itself. Each well-formed request is proved; any other gets no proof. -/
def OnceBatches (first : ProofFiles) (view : ServiceView (keyedBatches setup.Places)) : Prop := let commitments := (view.commitment, first.safeguardCommitment)
  ∀ index places file packages, view.batches[index]? = some (places, file, packages) → let proof := setup.sealing.proofOf first places file.1; let shared := file.2.1
    ∃ evidence reports, (∀ part, (index, (), part) ∈ view.parts → part = some (shared, evidence, reports)) ∧
      (∀ slot < setup.schedules.slots, (onceReadings hash commitments (proof shared) evidence slot).isSome ∧ ∃ bits, setup.outer.OpensAt hash commitments (proof shared) evidence slot bits) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if setup.WellFormed (0 :: member.prompt) member.output then
        ∃ client ∈ own, provider.OnceProved safeguard weights hash commitments member slot (proof { shared with client }) (proof shared) evidence reports
      else own = none
/-- Both commitments open to the secrets, and each batch lies on the first files. -/
def OnceServed (view : ServiceView (keyedBatches setup.Places)) : Prop := ∃ first ∈ view.published.head?, Opens safeguard weights hash (view.commitment, first.safeguardCommitment) ∧
  (∀ shown ∈ view.batches, OnFiles view.published shown.2.1.2.1) ∧ provider.OnceBatches safeguard weights hash first view
/-- Each turn within the budget is served. Clients' checks and bit checks read the first files; later files on the copies are links. A client's batch lies on the last copies. -/
def OnceServedWithLinks (view : ServiceView (keyedTurns setup.Places)) : Prop := ∃ first ∈ view.published.head?, Opens safeguard weights hash (view.commitment, first.safeguardCommitment) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  provider.OnceBatches safeguard weights hash first view.withoutLinks
section
variable {modes : Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ} (Y : Outer modes) (Opens : Commitment × Commitment → Prop)
abbrev BatchesBy := Y.Batches (fun _ member => setup.WellFormed (0 :: member.prompt) member.output) (fun _ => provider.score weights) (fun _ => setup.schedules.slots) (fun _ => setup.IsVerdict weights safeguard) hash
/-- The same, by any verifier under keys. -/
def ServedBy (view : ServiceView (keyedBatches setup.Places)) : Prop := ∃ first ∈ view.published.head?, Opens (view.commitment, first.safeguardCommitment) ∧
  (∀ shown ∈ view.batches, OnFiles view.published shown.2.1.2.1) ∧ provider.BatchesBy safeguard weights hash Y first view
def ServedWithLinksBy (view : ServiceView (keyedTurns setup.Places)) : Prop := ∃ first ∈ view.published.head?, Opens (view.commitment, first.safeguardCommitment) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  provider.BatchesBy safeguard weights hash Y first view.withoutLinks
end
omit budget safeguard weights hash
section
variable (step : Stamping Seal setup.Places)
def argumentBehind (routines : provider.Routines) (verifier : Commitment → List Token × List Token → setup.KeyedProof → OracleAlgorithm 256 Bool) := setup.outer.argument (Ix := setup.Weights) (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned)
  (fun made => setup.sealingUnder (step.bytes made)) (setup.indexingUnder <| step.bytes ·) step.stamp (.refl _) (fun _ => provider.somePlaces) step.run
  (fun made weights => provider.taggedUnder (step.bytes made) (routines weights).2.tables setup.kernel.forest) (fun weights => (weights, (routines weights).1)) endRule verifier
def argumentSimulatorBehind (places : setup.Places) := setup.outer.argumentSimulator (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned)
  (fun made => setup.sealingUnder (step.bytes made)) (setup.indexingUnder <| step.bytes ·) step.stamp (.refl _) (fun _ => places) (provider.bareSimulatorBehind step)
end
/-- **The argument**: the committer also makes all seals, and the prover serves one request. -/
def onceArgument (routines : provider.Routines) := provider.argumentBehind setup.stamping routines fun commitment text proof => (setup.onceVerify commitment text.1 text.2 proof).asExperimentStep.toCommitAndProve
def onceArgumentSimulator (places : setup.Places) := provider.argumentSimulatorBehind setup.stamping places
end Provider

/-! ## Proofs -/

namespace Once.Proof
open Final.Proof Final.Keyed.Proof
variable {setup : Setup} {safeguard : setup.Safeguard} {weights : setup.Weights}
section
variable (formed : setup.Formed) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) (routine : Routine setup provider.plans safeguard weights)
variable {step : Stamping Seal setup.Places} {P : Type} (kept : step.Made → List ProofFiles → P) {modes : step.Made → Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ} {Y : ∀ z, Outer (modes z)}
  (bridge : ∀ h, ∀ z ∈ (step.run.run h).support, (Y z).Bridges (setup.sealingUnder (step.bytes z)) (step.stamp z) h) {more} (few : step.run.QueryBound more) (once : ∀ z cs files, ((step.stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49))
theorem batchesBy {modes : Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ} {Y : Outer modes} {hash first} {view : ServiceView (keyedBatches setup.Places)} {tag} (scored : ∀ m r, tag m r = withClass ((provider.score weights r).getD 0) r)
    (k : Y.AllPass (setup.kernel.relation weights) (setup.kernel.IsRight · weights.1 safeguard.1) (fun _ => setup.schedules.slots) (endRule.on hash) first (view.onRequests tag)) : provider.BatchesBy safeguard weights hash Y first view := by
  refine Outer.batches scored (fun m r => ?_) (fun _ _ _ _ => (right_iff ..).1) k
  have z := claimed provider weights m r; dsimp only at z ⊢; rw [score_eq] at z
  split <;> rename_i fit; exacts [by rwa [if_pos fit] at z, by rw [if_neg fit] at z; exact z.2]
include formed
include bridge in
theorem aloneBehind : HoldsInEveryRun (provider.aloneBehind step kept routine) provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → ∃ z ∈ (step.run.run h).support, ∃ p, view.published = kept z p ∧
    provider.ServedBy safeguard weights hash (Y z) ((setup.sealed (step.bytes z)).Opens safeguard weights hash) { view with published := p } := by
  have k := Spun.servesOnceBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp kept (provider.somePlaces, someTag) setup.kernel.forest (checked setup.accepted).1 (plannedAll provider).1 (ownMeets provider routine) formed (plansFree provider) bridge
    (provider.plans.links setup.schedules.pair) provider.batchLimit (2 ^ 64) (2 ^ 64)
  rintro run _ view seen finds hash rfl
  obtain ⟨z, u, w, y, e⟩ := k.onRequests (admitted provider weights) run _ view seen finds
  have e' : w = _ := congrArg (fun v : ServiceView { keyedBatches setup.Places with Published := P } => ({ v with published := w.published } : ServiceView (keyedBatches setup.Places))) e.symm
  rw [e'] at y; obtain ⟨first, m, a, b, c⟩ := y
  exact ⟨z, u, w.published, congrArg (·.published) e, first, m, opens_under provider _ a, fun y m => (b _ (List.mem_map_of_mem m) :), batchesBy provider (view := { view with published := w.published }) (fun _ _ => rfl) c⟩
include bridge in
theorem renewingBehind [Lifetime] {budget} (renews : provider.Renews budget) : HoldsInEveryRun (provider.renewingBehind step kept budget routine) provider.limitsWithLinks fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    ∃ z ∈ (step.run.run h).support, ∃ p, view.published = kept z p ∧ provider.ServedWithLinksBy budget safeguard weights hash (Y z) ((setup.sealed (step.bytes z)).Opens safeguard weights hash) { view with published := p } := by
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := setup.kernel) (planned provider) renews.1 rfl rfl rfl renews.2.2.2 0 0
  have k := Spun.servesBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp kept (provider.somePlaces, someTag) provider.trees (checked setup.accepted).1 (plannedAll provider).1 (ownMeets provider routine) formed (plansFree provider) bridge
    links light budget Lifetime.turns (2 ^ 64) (2 ^ 64)
  rintro run _ view seen finds hash rfl
  obtain ⟨z, u, w, y, e⟩ := HoldsInEveryRun.onRequests k (change := (setup.kernel.scores provider.firstClass weights).tag) (admits := provider.limitsWithLinks.admits)
    (fun | none, _, y => List.map_eq_nil_iff.2 y | some m, l, y => (provider.admits ..).2 (classes _ _ _ (fun _ => 0) _ y)) run _ view seen finds
  have e' : w = _ := congrArg (fun v : ServiceView { keyedTurns setup.Places with Published := P } => ({ v with published := w.published } : ServiceView (keyedTurns setup.Places))) e.symm
  refine ⟨z, u, w.published, congrArg (·.published) e, ?_⟩
  generalize w.published = p at e'
  let v : ServiceView (keyedTurns setup.Places) := { view with published := p }
  obtain rfl : w = v.onRequests (setup.kernel.scores provider.firstClass weights).tag := e'
  obtain ⟨first, m, a, b, c, d⟩ := y
  obtain ⟨u₁, u₂, u₃⟩ := untagged (setup.kernel.scores provider.firstClass weights).tag v
  refine ⟨first, m, opens_under provider _ a, fun t x e => ?_, fun t p f own more e => u₃ ▸ c t p f _ _ (List.getElem?_map.trans (congrArg _ e)), batchesBy provider (fun m r => ?_) (u₂ ▸ d)⟩
  · have := b t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simpa only [List.forall_mem_map] using this
  · exact congrArg (fun f : ClientRequest → Option ℕ => withClass ((f r).getD 0) r) (congrFun₂ (score_eq provider) weights m)
include few once
theorem asksBehind (budget) : (provider.renewingBehind step kept budget routine).AsksAtMost (more + setup.schedules.pair.sizes.start + (2 ^ 48 + 2 ^ 49)) (setup.schedules.pair.batchEffort + setup.kernel.atLink.toPair.sizes.start + (5 * 2 ^ 47 + 4)) 0 :=
  Guarded.asks_change (Spun.asksBehind _ _ _ _ _ kept _ _ (checked setup.accepted).1 (plannedAll provider).1 (ownMeets provider routine) formed (plansFree provider) (checked setup.accepted).2.1 once few budget) _
include same
attribute [local irreducible] ZeroKnowledgeBy in
theorem addedBehind (batches queries bitChecks) : ZeroKnowledgeBy ((Setup.addingBehind step kept).simulator (standIn.bareSimulatorBehind step)) ((provider.bareBehind step routine).recast (Setup.addingBehind step kept))
    (setup.kernel.tells provider.tables (weights, safeguard)) ⟨provider.tables.admits, batches, queries, bitChecks⟩
    (setup.kernel.leakError provider.planned (up provider.plans.tails.count) batches (queries + batches * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more)) := by
  rw [← ownTells provider routine, show provider.tables.admits = standIn.tables.admits from funext₂ fun _ _ => propext ((provider.admits ..).trans (standIn.admits ..).symm)]
  cases provider; cases same
  exact Spun.hidesOnceBehind _ _ _ _ _ kept _ _ (checked setup.accepted).1 (plannedAll standIn).1 (ownMeets standIn routine) formed (plansFree standIn) (checked setup.accepted).2.1 once few ..
omit formed same standIn routine few once in
theorem aloneSmall {b q} (few : b ≤ provider.batchLimit) (asked : q ≤ 2 ^ 64) (le : more ≤ 2 ^ 43) : setup.kernel.leakError provider.planned (up provider.plans.tails.count) b (q + b * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more) + 1 / 2 ^ 250 ≤ keyedHidingError setup := by
  obtain ⟨u, v⟩ := le_min_iff.1 few
  have k := Keyed.Proof.small (q := q + b * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more) v (by omega)
  refine (add_le_add_left (((offered provider).1 b u 0 0).2 _) _).trans ?_
  unfold keyedHidingError tier; split
  · rw [if_pos rfl]; exact k.1
  · rw [if_neg (by norm_num)]; exact k.2
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAloneBehind : ZeroKnowledgeBy (standIn.simulatorBehind step kept) (provider.aloneBehind step kept routine) (provider.leakWithBits safeguard weights) provider.limits
    (setup.kernel.leakError provider.planned (up provider.plans.tails.count) provider.batchLimit (2 ^ 64 + provider.batchLimit * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more)) := by
  have plain {I : Interface} (service : Service I) : service.showing id = service := FlashProve.Final.Proof.showing_id service
  refine Eq.mp (congrArg (ZeroKnowledgeBy _ · _ _ _) (plain _)) (classesKeepHiding (I := { keyedBatches setup.Places with Published := P }) (fun _ => provider.score weights) (Eq.mpr (congrArg (ZeroKnowledgeBy _ · _ _ _) (plain _)) (addedBehind formed provider standIn same routine kept few once _ (2 ^ 64) (2 ^ 64)))
    Provider.numbers (fun b => provider.shownVerdicts safeguard weights b.mode b.members) (admitted provider weights) fun b => ?_)
  have := congrFun (leak_eq provider safeguard weights) ⟨some b.mode, b.members⟩
  simp only [Labels.leak, Labels.batch, Labels.tag, leakWithLinks, Guarded.scores, Option.bind_some, score_eq, Provider.leakWithLinks, Spun.tells, PMF.pure_map] at this ⊢
  obtain ⟨⟨-, u⟩, v⟩ := (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl))).imp_left Prod.mk.inj
  exact congrArg PMF.pure (Prod.ext (Option.some.inj u) (Option.some.inj v))
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesRenewingBehind [Lifetime] {budget} (renews : provider.Renews budget) : ZeroKnowledgeBy (standIn.simulatorWithLinksBehind step kept budget) (provider.renewingBehind step kept budget routine) (provider.leakWithLinks safeguard weights) provider.limitsWithLinks
    (linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more) (tier setup.schedules.pair)) := by
  cases provider with | mk _ _ _ _ _ _ endTokens places => ?_
  cases same; let A : Provider setup := { standIn with endTokens }
  obtain ⟨⟨-, links, hopes, -, rare⟩, small⟩ := links_plain (S := setup.kernel) (planned A) renews.1 rfl rfl rfl renews.2.2.2 Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more)
  have a := Spun.hidesBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp kept (places, someTag) (A.somePlaces, someTag) (checked setup.accepted).1 (plannedAll A).1 (ownMeets A routine) formed (plansFree A)
    (checked setup.accepted).2.1 once few links hopes rare renews.2.1 Lifetime.turns (2 ^ 64) (2 ^ 64)
  dsimp only at a; rw [ownTells A routine] at a
  have b := Grading.zeroKnowledge (I := { keyedTurns setup.Places with Published := P }) (setup.kernel.scores A.firstClass weights) (limits := Limits.withLinks ⟨A.tables.admits, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (grading := A.limitsWithLinks)
    ⟨rfl, rfl, rfl, fun | none, _, y => List.map_eq_nil_iff.2 y | some m, l, y => (A.admits ..).2 (classes _ _ _ (fun _ => 0) _ y)⟩ (fun _ _ _ _ _ => trivial) a
  rw [leak_eq A] at b
  exact b.mono' small
omit formed same standIn routine few once provider in
theorem renewingSmall [Lifetime] {budget : LinkBudget} (few : budget.links ≤ 2 ^ 15) (le : more ≤ 2 ^ 43) :
    linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more) (tier setup.schedules.pair) + 1 / 2 ^ 250 ≤ keyedHidingErrorWithLinks setup := smallLinked few le_rfl (by omega) (Lifetime.tiers _)
end
theorem batches (provider : Provider setup) {hash first view} (k : provider.BatchesBy safeguard weights hash setup.outer first view) : provider.OnceBatches safeguard weights hash first view := fun i places file packages e => by
  obtain ⟨evidence, reports, a, b, c⟩ := k i places file packages e
  refine ⟨evidence, reports, a, b, fun member slot own m => ?_⟩
  have g := c member slot own m
  split <;> rename_i fit
  · rw [if_pos fit] at g; obtain ⟨client, o, s, u, v, w, x, y, r, z⟩ := g; exact ⟨client, o, s, u, v, w, x, _, r, z⟩
  · rwa [if_neg fit] at g
theorem opensOwn {made h cs} (k : (setup.sealed (setup.stamping.bytes made)).Opens safeguard weights h cs) : Provider.Opens safeguard weights h cs := (setup.opens_stamped setup.own made ..).1 k
theorem bridged (formed : setup.FormedOnce) (h) : ∀ z ∈ (setup.stamping.run.run h).support, setup.outer.Bridges (setup.sealingUnder (setup.stamping.bytes z)) (setup.stamping.stamp z) h := fun z u => by
  obtain rfl : z = _ := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ u); exact PublicFiles.bridged formed h
variable (formed : setup.FormedOnce) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) (routine : Routine setup provider.plans safeguard weights)
include formed
theorem servesAlone : HoldsInEveryRun (provider.onceAlone routine) provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → provider.OnceServed safeguard weights hash view := fun run h view seen finds hash e => by
  obtain ⟨_, -, _, rfl, first, m, a, b, c⟩ := aloneBehind formed.1 provider routine (fun _ => id) (bridged formed) run h view seen finds hash e
  exact ⟨first, m, opensOwn a, b, batches provider c⟩
theorem renewing [Lifetime] {budget} (renews : provider.Renews budget) : HoldsInEveryRun (provider.onceRenewing routine budget) provider.limitsWithLinks fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    provider.OnceServedWithLinks budget safeguard weights hash view := fun run h view seen finds hash e => by
  obtain ⟨_, -, _, rfl, first, m, a, b, c, d⟩ := renewingBehind formed.1 provider routine (fun _ => id) (bridged formed) renews run h view seen finds hash e
  exact ⟨first, m, opensOwn a, b, c, batches provider d⟩
include same
theorem hidesAlone : ZeroKnowledgeBy standIn.onceSimulator (provider.onceAlone routine) (provider.leakWithBits safeguard weights) provider.limits
    (setup.kernel.leakError provider.planned (up provider.plans.tails.count) provider.batchLimit (2 ^ 64 + provider.batchLimit * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42)) :=
  hidesAloneBehind formed.1 provider standIn same routine _ (PublicFiles.cheap formed setup.accepted).1 (PublicFiles.cheap formed setup.accepted).2
theorem hidesRenewing [Lifetime] {budget} (renews : provider.Renews budget) : ZeroKnowledgeBy (standIn.onceSimulatorWithLinks budget) (provider.onceRenewing routine budget) (provider.leakWithLinks safeguard weights) provider.limitsWithLinks
    (linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42) (tier setup.schedules.pair)) :=
  hidesRenewingBehind formed.1 provider standIn same routine _ (PublicFiles.cheap formed setup.accepted).1 (PublicFiles.cheap formed setup.accepted).2 renews
end Once.Proof

/-! ## The statements -/

namespace Once
variable {setup : Setup} (formed : setup.FormedOnce)
include formed
/-- **Statement 4 under keys.** -/
theorem completeness [Lifetime] (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (routine : Routine setup provider.plans safeguard weights) :
    HoldsInEveryRun (provider.onceService routine) provider.limits (provider.OnceServed safeguard weights) ∧
    ∀ budget, provider.Renews budget → HoldsInEveryRun (provider.onceServiceWithLinks routine budget) provider.limitsWithLinks (provider.OnceServedWithLinks budget safeguard weights) :=
  ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.servesAlone formed provider routine) (fun _ _ _ => id) run h view seen h rfl,
    fun _ renews run h view seen => Compiler.Proof.underRule_of_found (Proof.renewing formed provider routine renews) (fun _ _ _ => id) run h view seen h rfl⟩
/-- **Statement 5 under keys**, by the simulators of any stand-in on the same plans. Leaks and errors are those under the batch's key alone. -/
theorem zeroKnowledge [Lifetime] (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) (safeguard : setup.Safeguard) (weights : setup.Weights) (routine : Routine setup provider.plans safeguard weights) :
    (ZeroKnowledgeBy standIn.onceSimulatorForClients (provider.onceService routine) (provider.clientLeak weights) { provider.limits with parts := 0 } (keyedHidingError setup) ∧
      ZeroKnowledgeBy standIn.onceSimulator (provider.onceService routine) (provider.leakWithBits safeguard weights) provider.limits (keyedHidingError setup)) ∧
    ∀ budget, provider.Renews budget → let service := provider.onceServiceWithLinks routine budget
      ZeroKnowledgeBy (standIn.onceSimulatorWithLinks budget) service (provider.leakWithLinks safeguard weights) provider.limitsWithLinks (keyedHidingErrorWithLinks setup) ∧
      ZeroKnowledgeBy (standIn.onceSimulatorForClientsWithLinks budget) service (provider.clientLeakWithLinks weights) { provider.limitsWithLinks with parts := 0 } (keyedHidingErrorWithLinks setup) := by
  have a : ZeroKnowledgeBy _ (provider.onceService routine) _ _ (keyedHidingError setup) :=
    ((Proof.hidesAlone formed provider standIn samePlans routine).underRule endRule_rare).mono' (Proof.aloneSmall provider le_rfl le_rfl (by norm_num))
  have b := withoutParts (limits := { provider.limits with parts := 0 }) rfl [] fun run => a ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
  rw [show (fun b => (provider.leakWithBits safeguard weights b).map fun told => (told.1, ())) = provider.clientLeak weights from funext fun _ => PMF.pure_map ..] at b
  refine ⟨⟨b, a⟩, fun budget renews => ?_⟩
  have a : ZeroKnowledgeBy _ (provider.onceServiceWithLinks routine budget) _ _ (keyedHidingErrorWithLinks setup) :=
    ((Proof.hidesRenewing formed provider standIn samePlans routine renews).underRule endRule_rare).mono' (Proof.renewingSmall renews.2.2.1 (by norm_num))
  have b := withoutParts (limits := { provider.limitsWithLinks with parts := 0 }) rfl none fun run => a ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
  rw [show (fun b => (provider.leakWithLinks safeguard weights b).map fun told => (told.1, ())) = provider.clientLeakWithLinks weights from funext fun ⟨m, _⟩ => by cases m <;> exact PMF.pure_map ..] at b
  exact ⟨a, b⟩
end Once
end KL.Final
