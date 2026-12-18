-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceJudgeServe.lean: statements 4 and 5 for a judge under keys for the batch and for the one-time files, with renewals and on one copy. After KL/FinalKeyedJudgeServe and KL/FinalKeyedJudgeOnce. -/
import KL.OnceJudge
import KL.OnceStamp
import KL.OnceReady
import KL.FinalKeyedJudgeOnce
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference in
theorem VerifiableInference.Service.AsksAtMost.more {I : VerifiableInference.Interface} {s : VerifiableInference.Service I} {a b a' b'} (k : s.AsksAtMost a b 0) (u : a ≤ a') (v : b ≤ b') : s.AsksAtMost a' b' 0 :=
  let ⟨Q, asks⟩ := k; ⟨Q, ManyProofsKit.qb_mono u asks.1, asks.2.1, fun σ z => (asks.2.2 σ z).imp_left fun w _ _ => (w _ _).imp_left (ManyProofsKit.qb_mono v)⟩
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal Classical
variable (judge : Judge)
/-- The files' bytes, with the tags of these indexes behind the first bytes of the one-time programs. -/
def stamped (made : Stamps) : Names judge.kernel.Mode := judge.kernel.ownNames.stamped (judge.kernel.tagsOf made)
abbrev making := judge.outer.make.asExperimentStep
/-- **What the provider adds**: the openings of the one-time indexes in the first files, the batch's tag, its openings and all seals in each batch's file. -/
abbrev addingOnce := judge.kernel.behind judge.stamped (fun _ => judge.schedules.describe.length) (fun _ => judge.schedules.indexFrame) () judge.outer.stamp fun _ => id
abbrev addingOnceLinked := judge.kernel.behindLinked judge.stamped (fun _ => judge.schedules.describe.length) (fun _ => judge.schedules.indexFrame) () judge.outer.stamp fun _ => id
variable {judge}
section
variable (plans : Scrolls) (tables : judge.kernel.Witnesses) (trees : ℕ) (made : Stamps)
abbrev stampedProvers := judge.kernel.dressedTagged (plans.plans judge.schedules.pair) tables ((), someTag) trees (judge.stamped made) judge.schedules.describe.length
abbrev stampedRenewals := judge.kernel.laterTagged (plans.plans judge.schedules.pair) tables (plans.links judge.schedules.pair) ((), someTag) trees (judge.stamped made) judge.schedules.describe.length
end
namespace Routine
variable {plans : Scrolls} {safeguard : judge.Safeguard} {weights : judge.Weights} (routine : Routine judge plans safeguard weights) (budget : LinkBudget)
def onceRenewing : Service (keyedTurns Unit) := let trees := max judge.kernel.forest judge.kernel.atLink.forest
  (Service.recast judge.addingOnceLinked (.after (I := turnsAt (Unit × Tag)) judge.making fun made => ((stampedProvers plans routine.tables trees made).linkingService (stampedRenewals plans routine.tables trees made) (weights, safeguard)).within budget) :)
def onceAlone : Service (keyedBatches Unit) :=
  (Service.recast judge.addingOnce (.after (I := proofsOnly (Unit × Tag) (List ProofFiles) ℕ) judge.making fun made => (stampedProvers plans routine.tables judge.kernel.forest made).service (weights, safeguard)) :)
/-- **The service under keys** first makes the indexes of the one-time programs. A budget without links is one copy. -/
def onceService : Service (keyedTurns Unit) := (routine.onceRenewing budget).underRule endRule
end Routine
namespace Provider
/-- **The simulators** run the first step and add the same, on their own answers. -/
def onceSimulator (provider : judge.Provider) (budget : LinkBudget) : ServiceSimulator (keyedTurns Unit) (Option (List Bool × List ℕ)) (Option (List ℕ)) := judge.addingOnceLinked.simulator (ServiceSimulator.after (I := turnsAt (Unit × Tag)) judge.making fun made table =>
  ((stampedProvers provider.plans provider.tables provider.trees made).linkingSimulator (stampedRenewals provider.plans provider.tables provider.trees made) table).within budget)
def onceSimulatorAlone (provider : judge.Provider) : ServiceSimulator (keyedBatches Unit) (List Bool × List ℕ) (List ℕ) :=
  judge.addingOnce.simulator (ServiceSimulator.after (I := proofsOnly (Unit × Tag) (List ProofFiles) ℕ) judge.making fun made table => (stampedProvers provider.plans provider.tables judge.kernel.forest made).simulator table)
variable (budget : LinkBudget) (safeguard : judge.Safeguard) (weights : judge.Weights) (hash : Hash)
/-- An ask gets the openings of all slots, which can be read; under Service.withBits the service makes this ask itself. Each request that is asked is proved, and its bit is read off its slot; any other gets no proof. -/
def OnceBatches (first : ProofFiles) (view : ServiceView (keyedBatches Unit)) : Prop := let commitments := (view.commitment, first.safeguardCommitment); let bitCheck := judge.onceBitCheck
  ∀ index file packages, view.batches[index]? = some ((), file, packages) → let proof := judge.sealing.proofOf first () file.1; let shared := file.2.1
    ∃ evidence reports, let readings := (bitCheck.read commitments (bitCheck.shared (proof shared)) evidence).evaluate hash
      (∀ part, (index, (), part) ∈ view.parts → part = some (shared, evidence, reports)) ∧ (∀ slot < judge.schedules.slots, (readings slot).isSome ∧ ∃ bits, judge.outer.OpensAt hash commitments (proof shared) evidence slot bits) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if judge.Asked member then ∃ client ∈ own, let mine := proof { shared with client }
        (bitCheck.check commitments member.prompt member.output mine).evaluate hash = true ∧ bitCheck.shared mine = bitCheck.shared (proof shared) ∧
        ∃ reading ∈ readings (bitCheck.slot mine), judge.IsReading weights safeguard member.prompt member.output reading ∧
          bitCheck.slot mine = slot ∧ judge.outer.OpensAt hash commitments (bitCheck.shared mine) evidence slot reading.2 ∧ ∃ report ∈ reports[slot]?, judge.IsReading weights safeguard member.prompt member.output ((), report)
      else own = none
/-- As KeyedServed and KeyedServedOnce. -/
def OnceServed (view : ServiceView (keyedTurns Unit)) : Prop := ∃ first ∈ view.published.head?, Opens safeguard weights hash (view.commitment, first.safeguardCommitment) ∧ view.ServedWithin budget ∧
  (∀ turn file own more, view.batches[turn]? = some (some (), some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧ OnceBatches safeguard weights hash first view.withoutLinks
def OnceServedAlone (view : ServiceView (keyedBatches Unit)) : Prop := ∃ first ∈ view.published.head?, Opens safeguard weights hash (view.commitment, first.safeguardCommitment) ∧
  (∀ shown ∈ view.batches, OnFiles view.published shown.2.1.2.1) ∧ OnceBatches safeguard weights hash first view
end Provider
namespace Proof
variable (formed : judge.FormedOnce) (standIn : judge.Provider) {safeguard : judge.Safeguard} {weights : judge.Weights} (routine : Routine judge standIn.plans safeguard weights) {budget} (renews : standIn.Renews budget)
theorem opensAt {s w h c c' made} (k : (judge.kernel.named (judge.stamped made)).Opens standIn.planned (standIn.tables.named _) (w, s) (endRule.on h) c c') : Provider.Opens s w h (c, c') :=
  let ⟨⟨r, a⟩, b⟩ := k; let ⟨t, b⟩ := b (); let A := judge.kernel.named (judge.stamped made)
  ⟨⟨((A.staff standIn.planned (standIn.tables.named _)).randomness r, ((A.lots standIn.planned).salts r).1), (a ()).trans (evaluate_underRule ..).symm⟩, (t.1, t.2.1), b.trans (evaluate_underRule ..).symm⟩
theorem onceBatches {hash first} {view : ServiceView (keyedBatches Unit)} (k : judge.outer.AllPass (judge.kernel.relation weights) (judge.kernel.IsRight · weights.1 safeguard.1) (fun _ => judge.schedules.slots) (endRule.on hash) first view) :
    Provider.OnceBatches safeguard weights hash first view := fun i file packages e => by
  obtain ⟨⟨_, evidence, reports⟩, a, parts⟩ := k i _ e
  obtain ⟨rfl, b, c⟩ := Outer.delivered a
  refine ⟨evidence, reports, parts, b, fun member slot own m => ?_⟩
  have g := c _ slot own m
  split <;> rename_i fit <;> rw [← relation_iff judge weights] at fit; swap; · erw [if_neg fit] at g; exact g
  erw [if_pos fit] at g; obtain ⟨client, o, -, v, x, r, y, s, -, t, t', q, a, b⟩ := g
  exact ⟨client, o, v, x, r, y, right judge weights safeguard _ _ r s, t, t', q, a, right judge weights safeguard _ _ ((), q) b⟩
include formed
omit formed in
theorem admitsAll : standIn.tables.admits = fun _ l => l.length ≤ judge.schedules.slots := funext fun m => congrFun standIn.admits m
theorem readyAt (x) : judge.kernel.ReadyAt standIn.planned routine.tables standIn.tables (weights, safeguard) standIn.plans.certs standIn.plans.tails x judge.schedules.describe.length :=
  have F := Spun.formedNamed x formed.1
  have c := Spun.vouched_tagged (front := judge.schedules.describe.length) ((Says.Judging.checked judge.accepted).1.renamed x.bound x.guardBound x.frame x.guardFrame x.describe) F.free F.none
  have m : judge.kernel.MeetsAt standIn.planned standIn.tables.admits routine.tables (weights, safeguard) := admitsAll standIn ▸ routine.meets
  ⟨⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩, ((planned standIn).2.1.named _).tagged F.free (plansFree standIn), (m.named x).tagged F.free (plansFree standIn)⟩
theorem cheapAt (x) : ((judge.kernel.sealingAt x judge.schedules.describe.length judge.schedules.indexFrame).make ()).asExperimentStep.QueryBound (2 ^ 48) ∧
    ∀ made cs mode files links, ((judge.kernel.sealingAt x judge.schedules.describe.length judge.schedules.indexFrame).paste made cs mode files links).asExperimentStep.QueryBound (5 * 2 ^ 47 + 4) := by
  obtain ⟨c, calls, -⟩ := Says.Judging.checked judge.accepted; have n := (judge.kernel.named x).index.length_pieces; have F := Spun.formedNamed x formed.1
  replace calls : (judge.kernel.named x).queries + (judge.kernel.named x).guard.queries + 2 * (judge.kernel.named x).index.counts.sum ≤ 2 ^ 48 := calls
  exact ⟨FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_indexer F _ _) (by omega)),
    fun _ _ _ _ _ => FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_paste F _ _ _ _ (c.renamed x.bound x.guardBound x.frame x.guardFrame x.describe).passes ..) (by show 2 * ((judge.kernel.named x).queries + (judge.kernel.named x).guard.queries + 2 * (judge.kernel.named x).index.counts.sum) + _ + _ ≤ _; omega))⟩
theorem pasteAsksAt (x made cs mode files links) : ((judge.kernel.sealingAt x judge.schedules.describe.length judge.schedules.indexFrame).paste made cs mode files links).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) := by
  let G := Spun.named (judge.schedules.guarded (judge.settings.meaning judge.schedules judge.layout fun _ => True)) x; have F := Spun.formedNamed x formed.1
  refine SealsApart.paste_asks_of F (fun m => ?_) ..
  have k := SealsApart.leafy (G := G) ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8⟩ ((Says.Judging.checked judge.accepted).1.renamed ..) judge.schedules.describe.length G.bareKinds id m
  exact ⟨⟨k.1.1, by rintro _ ⟨⟩; exact k.1.2 _ rfl, k.1.3⟩, k.2.1, by rintro _ ⟨⟩; exact k.2.2 _ rfl⟩
theorem bridged (h) : let made := judge.outer.make.evaluate h; judge.outer.Bridges (judge.kernel.sealingAt (judge.stamped made) judge.schedules.describe.length judge.schedules.indexFrame) (judge.outer.stamp made) h :=
  Spun.bridged judge.kernel.ownNames _ _ judge.onceFrame formed.2.1 h
theorem bridgedAll (h) : ∀ made ∈ (judge.making.run h).support, judge.outer.Bridges (judge.kernel.sealingAt (judge.stamped made) judge.schedules.describe.length judge.schedules.indexFrame) (judge.outer.stamp made) h := fun z u => by
  obtain rfl : z = _ := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ u); exact bridged formed h
theorem cheapOnce : judge.making.QueryBound (2 ^ 42) ∧ ∀ made cs x, ((judge.outer.stamp made).paste cs x).asExperimentStep.QueryBound (2 ^ 49) := have c := Says.Judging.checked judge.accepted
  Spun.cheapOnce judge.kernel.ownNames judge.schedules.describe.length judge.schedules.indexFrame judge.onceFrame formed.2.1 c.1.passes c.2.1
theorem stampedAsks (made) : ((judge.kernel.sealingAt (judge.stamped made) judge.schedules.describe.length judge.schedules.indexFrame).stamped (judge.kernel.indexingAt (judge.stamped made) judge.schedules.describe.length judge.schedules.indexFrame ()) (.refl _) ℕ (judge.outer.stamp made)).Asks (2 ^ 48 + 2 ^ 49) (5 * 2 ^ 47 + 4) :=
  Sealing.stamped_asks (Sealing.asks (cheapAt formed _).1 (cheapAt formed _).2) ((cheapOnce formed).2 made)
theorem foundAlone : HoldsInEveryRun routine.onceAlone standIn.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Provider.OnceServedAlone safeguard weights hash view := by
  have k := Spun.ReadyAt.servesAlone (some := ()) ((), someTag) judge.kernel.forest (fun z => readyAt formed standIn routine (judge.stamped z)) formed.1 (bridgedAll formed) (standIn.plans.links judge.schedules.pair) standIn.batchLimit (2 ^ 64) (2 ^ 64)
  rw [admitsAll] at k
  rintro run _ view seen finds hash rfl
  obtain ⟨_, first, m, a, b, c⟩ := k run _ view seen finds
  exact ⟨first, m, opensAt standIn a, b, onceBatches c⟩
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAlone : ZeroKnowledgeBy standIn.onceSimulatorAlone (routine.onceAlone.underRule endRule) (Provider.leakWithBits safeguard weights) standIn.limits judge.keyedErrorOnce := by
  have k := Spun.ReadyAt.hidesAlone ((), someTag) (fun z => readyAt formed standIn routine (judge.stamped z)) (stampedAsks formed) (cheapOnce formed).1 standIn.batchLimit (2 ^ 64) (2 ^ 64)
  dsimp only at k; rw [admitsAll, tells_own standIn routine] at k
  refine (k.underRule endRule_rare).mono' ?_
  have v : standIn.batchLimit ≤ 2 ^ 15 := min_le_right ..
  have k := Keyed.Proof.small (q := 2 ^ 64 + standIn.batchLimit * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42) v (by omega)
  refine (add_le_add_left (((offered standIn).1 _ (min_le_left ..) 0 0).2 _) _).trans ?_
  unfold keyedErrorOnce keyedHidingError tier; split
  · rw [if_pos rfl]; exact k.1
  · rw [if_neg (by norm_num)]; exact k.2
include renews
theorem onceFound [Lifetime] : HoldsInEveryRun (routine.onceRenewing budget) standIn.limitsWithLinks fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Provider.OnceServed budget safeguard weights hash view := by
  obtain ⟨⟨-, u, -, x, -⟩, -⟩ := links_plain (S := judge.kernel) (Bool.and_eq_true_iff.1 standIn.accepted).1 renews.1 rfl rfl rfl renews.2.2.2 0 0
  have k := Spun.ReadyAt.serves (some := ()) ((), someTag) standIn.trees (fun z => readyAt formed standIn routine (judge.stamped z)) formed.1 (bridgedAll formed) u x budget Lifetime.turns (2 ^ 64) (2 ^ 64)
  rw [admitsAll] at k
  rintro run _ view seen finds hash rfl
  obtain ⟨_, first, m, a, b, c, d⟩ := k run _ view seen finds
  exact ⟨first, m, opensAt standIn a, b, (c · ()), onceBatches d⟩
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
theorem onceHides [Lifetime] : (routine.onceRenewing budget).AsksAtMost (2 ^ 51) (4 * 2 ^ 51 + 2 ^ 48 + (5 * 2 ^ 47 + 4)) 0 ∧
    ZeroKnowledgeBy (standIn.onceSimulator budget) (routine.onceRenewing budget) (leakWithLinks (Provider.leakWithBits safeguard weights)) standIn.limitsWithLinks
      (judge.kernel.linkError standIn.planned (1 / 2 ^ 180) budget Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42)) := by
  obtain ⟨-, -, start, effort⟩ := planned standIn
  obtain ⟨⟨-, u, v, -, y⟩, -⟩ := links_plain (S := judge.kernel) (Bool.and_eq_true_iff.1 standIn.accepted).1 renews.1 rfl rfl rfl renews.2.2.2 0 0
  obtain ⟨a, k⟩ := Spun.ReadyAt.hides ((), someTag) (fun z => readyAt formed standIn routine (judge.stamped z)) (stampedAsks formed) (cheapOnce formed).1 u v y renews.2.1 Lifetime.turns (2 ^ 64) (2 ^ 64)
  rw [admitsAll, tells_own standIn routine] at k
  exact ⟨a.more (by omega) (add_le_add_left (add_le_add effort (of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2).2.2.2) _), k⟩
omit formed in
theorem onceSmall [Lifetime] : judge.kernel.linkError standIn.planned (1 / 2 ^ 180) budget Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42) + 1 / 2 ^ 250 ≤ judge.keyedError :=
  (add_le_add_left ((offered standIn).2 renews.1 budget renews.2.1 renews.2.2.2 _ _ 0).2 _).trans (Keyed.Proof.smallLinked renews.2.2.1 le_rfl (by omega) (Lifetime.tiers _))
end Proof
variable (formed : judge.FormedOnce) (standIn : judge.Provider) {safeguard safeguard' : judge.Safeguard} {weights weights' : judge.Weights}
include formed
/-- **Statements 4 and 5 for a judge under keys**, with a fixed or drawn routine, by the simulator of any one provider on the plans. Leak and error are those under the batch's key alone. -/
theorem onceServes [Lifetime] {budget} (renews : standIn.Renews budget) :
    let Serves service error := HoldsInEveryRun service standIn.limitsWithLinks (Provider.OnceServed budget safeguard weights) ∧
      ZeroKnowledgeBy (standIn.onceSimulator budget) service (leakWithLinks (Provider.leakWithBits safeguard weights)) standIn.limitsWithLinks error
    (∀ routine : Routine judge standIn.plans safeguard weights, Serves (routine.onceService budget) judge.keyedError) ∧
    ∀ count (routines : Fin (count + 1) → Routine judge standIn.plans safeguard weights) keys,
      Serves ((fromKeys keys (drawnService fun i => (routines i).onceRenewing budget)).underRule endRule) (judge.keyedError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨fun routine => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.onceFound formed standIn routine renews) (fun _ _ _ => id) run h view seen h rfl,
      ((Proof.onceHides formed standIn routine renews).2.underRule endRule_rare).mono' (Proof.onceSmall standIn renews)⟩,
    fun _ routines keys => ⟨keyed_holds (I := keyedTurns Unit) keys (fun _ _ _ => id) fun i => Proof.onceFound formed standIn (routines i) renews,
      undrawn (keyed_hides (I := keyedTurns Unit) keys (fun i => Proof.onceHides formed standIn (routines i) renews) (Proof.onceSmall standIn renews)
        (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 51) (b := 4 * 2 ^ 51 + 2 ^ 48 + (5 * 2 ^ 47 + 4)) (by omega) (by omega)))⟩⟩
/-- **On one copy**, for clients alone and with bit checks. -/
theorem onceServesAlone (routine : Routine judge standIn.plans safeguard weights) : let service := routine.onceAlone.underRule endRule
    HoldsInEveryRun service standIn.limits (Provider.OnceServedAlone safeguard weights) ∧
    ZeroKnowledgeBy (standIn.onceSimulatorAlone.toldThrough (fun _ => id) fun _ => []) service (Provider.clientLeak judge) { standIn.limits with parts := 0 } judge.keyedErrorOnce ∧
    ZeroKnowledgeBy standIn.onceSimulatorAlone service (Provider.leakWithBits safeguard weights) standIn.limits judge.keyedErrorOnce := by
  have a := Proof.hidesAlone formed standIn routine
  have b := withoutParts (limits := { standIn.limits with parts := 0 }) rfl [] fun run => a ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
  exact ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.foundAlone formed standIn routine) (fun _ _ _ => id) run h view seen h rfl,
    Eq.mp (congrArg (ZeroKnowledgeBy _ _ · _ _) (funext fun x => show (Provider.leakWithBits safeguard weights x).map (fun told => (told.1, ())) = Provider.clientLeak judge x from PMF.pure_map ..)) b, a⟩
end KL.Final.Judge
