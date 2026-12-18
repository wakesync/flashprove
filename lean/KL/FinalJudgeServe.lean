-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeServe.lean: completeness and zero knowledge for a judge. -/
import KL.FinalJudge
import KL.KlpPair
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Ends KL.Main FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal Classical
noncomputable section
variable (judge : Judge)
/-- The requests that the judge proves: at class 20, valid, with room for the prompt, in words of 32 bits. -/
def Asked (member : ClientRequest) : Prop := judge.settings.Asks judge.schedules (request member.prompt member.output) ∧ ∀ word ∈ member.prompt, word < 2 ^ 32
def Planned (plans : Scrolls) : Prop := judge.settings.planned judge.schedules judge.layout judge.oneTimeNames judge.batchNames judge.certificates plans (tier judge.schedules.pair)
/-- The two shown bits of each slot. -/
def verdicts (weights : judge.Weights) (safeguard : judge.Safeguard) : List (List Token × List Token) → ℕ → ℕ :=
  judge.settings.said judge.schedules judge.layout (judge.layout.branch weights.1) (judge.layout.at .weight weights.1 weights.1) (judge.layout.at .guard weights.1 safeguard.1)
abbrev interface : Interface := ⟨Unit, List ProofFiles, Bytes, ProofFiles, Unit, ProofFiles × List Bytes⟩
abbrev interfaceWithLinks : Interface := (proofsOnly Unit (List ProofFiles) ℕ).withLinks (List ProofFiles)
/-- Plans that pass their check, and a rule to fill the prover's tables. -/
structure Provider where
  plans : Scrolls
  accepted : judge.Planned plans
  tables : judge.kernel.Witnesses
  meets : judge.kernel.Meets (plans.plans judge.schedules.pair) tables
  admits : tables.admits = fun _ requests => requests.length ≤ judge.schedules.slots
  verdicts : tables.verdict = fun _ secrets => judge.verdicts secrets.1 secrets.2
namespace Provider
variable {judge} (provider : judge.Provider)
abbrev planned : PairPlans := provider.plans.plans judge.schedules.pair
def batchLimit : ℕ := min (provider.plans.serves judge.schedules.pair) (2 ^ 15)
def limits : Limits Unit := { admits _ requests := requests.length ≤ judge.schedules.slots, batches := provider.batchLimit, queries := 2 ^ 64, parts := 2 ^ 64 }
def limitsWithLinks [Lifetime] : Limits (Option Unit) := Limits.withLinks { provider.limits with batches := Lifetime.turns }
abbrev compiled : BitCheckedProofService := ruledBitCheck (judge.kernel.bitCheckedService provider.planned provider.tables provider.batchLimit (2 ^ 64) (2 ^ 64))
def service (safeguard : judge.Safeguard) (weights : judge.Weights) : Service interface := provider.compiled.service safeguard weights
def Renews (budget : LinkBudget) : Prop := honestLinks judge.schedules provider.plans ∧ budget.links * Scrolls.reads judge.schedules.pair ≤ provider.plans.spare judge.schedules.pair ∧
  budget.links ≤ 2 ^ 15 ∧ budget.batches ≤ provider.plans.serves judge.schedules.pair
abbrev trees (_ : judge.Provider) : ℕ := max judge.kernel.forest judge.kernel.atLink.forest
abbrev provers := judge.kernel.dressed provider.planned provider.tables () provider.trees
abbrev renewals := judge.kernel.later provider.planned provider.tables (provider.plans.links judge.schedules.pair) () provider.trees
variable (budget : LinkBudget) (safeguard : judge.Safeguard) (weights : judge.Weights) (hash : Hash) (commitments : Commitment × Commitment)
def serviceWithLinks : Service interfaceWithLinks := ((provider.provers.linkingService provider.renewals (weights, safeguard)).within budget).underRule endRule
abbrev simulators : provider.compiled.Simulators := ruledSimulators (judge.kernel.simulators provider.planned provider.tables () provider.batchLimit (2 ^ 64) (2 ^ 64))
omit provider
def Opens : Prop := (∃ randomness, commitments.1 = (judge.commit weights randomness).evaluate hash) ∧ ∃ randomness, commitments.2 = (judge.commitSafeguard safeguard randomness).evaluate hash
variable (judge) in
def readings (shared : Proof) (evidence : List Bytes) := (judge.bitCheck.read commitments (judge.bitCheck.shared shared) evidence).evaluate hash
/-- The proof is accepted, and each bit check of the batch reads the request's verdict off its slot. -/
def Proved (member : ClientRequest) (proof : Proof) (BitChecked : Proof → List Bytes → Prop) : Prop :=
  (judge.bitCheck.check commitments member.prompt member.output proof).evaluate hash = true ∧ ∀ shared evidence, BitChecked shared evidence → judge.bitCheck.shared proof = judge.bitCheck.shared shared ∧
    ∃ reading ∈ readings judge hash commitments shared evidence (judge.bitCheck.slot proof), judge.IsReading weights safeguard member.prompt member.output reading
/-- Both commitments open to the secrets. An ask gets the openings of all slots, which can be read; under Service.withBits the service makes this ask itself. Each request of the judge's form is proved; any other gets a receipt alone. -/
def Served (view : ServiceView interface) : Prop :=
  let commitments := (view.commitment, (view.published.headD CodeToy.Argument.noFiles).safeguardCommitment)
  Opens safeguard weights hash commitments ∧ ∀ index file packages, view.batches[index]? = some ((), file, packages) →
    (∀ part, (index, (), part) ∈ view.parts → ∃ files evidence, part = some (files, evidence) ∧ ∀ slot < judge.schedules.slots, (readings judge hash commitments ((), files, none, none) evidence slot).isSome) ∧
    ∀ member files, (member, files) ∈ packages → if judge.Asked member then
      Proved safeguard weights hash commitments member ((), files, none, none) fun shared evidence => ∃ files, shared = ((), files, none, none) ∧ (index, (), some (files, evidence)) ∈ view.parts
    else files.client.length = 100 ∧ files = { CodeToy.Argument.noFiles with client := files.client }
/-- The same with renewals, as Final.Provider.ServedWithLinks. -/
def ServedWithLinks (view : ServiceView interfaceWithLinks) : Prop :=
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment); let held := besideSetup (first.weights, first.safeguardWeights)
  Opens safeguard weights hash commitments ∧ view.ServedWithin budget ∧
  (∀ turn file own more, view.batches[turn]? = some (some (), some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧
  ∀ index file packages, view.withoutLinks.batches[index]? = some ((), file, packages) → ∃ evidence reports,
    (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (file.1, evidence, reports)) ∧
    (∀ slot < judge.schedules.slots, (readings judge hash commitments ((), held file.1) evidence slot).isSome) ∧
    ∀ member slot own, (member, slot, own) ∈ packages → if judge.Asked member then
      ∃ client ∈ own, Proved safeguard weights hash commitments member ((), held { file.1 with client }) fun shared evidence' => shared = ((), held file.1) ∧ evidence' = evidence
    else own = none
variable (judge) in
/-- Which corrupted requests have the judge's form, and their numbers: nothing on weights or prompt. -/
def told (batch : VerifiableInference.Batch Unit) : List Bool × List ℕ := let corrupted := batch.members.zipIdx.filter (·.1.2); (corrupted.map (judge.Asked ·.1.1), corrupted.map (·.2))
variable (judge) in
def clientLeak (batch : VerifiableInference.Batch Unit) : PMF ((List Bool × List ℕ) × Unit) := PMF.pure (told judge batch, ())
/-- With a bit check, also the two bits of every slot. -/
def leakWithBits (batch : VerifiableInference.Batch Unit) : PMF ((List Bool × List ℕ) × List ℕ) :=
  PMF.pure (told judge batch, (List.range judge.schedules.slots).map (judge.verdicts weights safeguard (System.texts (batch.members.map (·.1)))))
end Provider
def zeroKnowledgeError : ℝ≥0∞ := Final.zeroKnowledgeError ⟨judge.toFiles, none, false⟩
end

namespace Proof
variable (judge : Judge)
theorem sizes : judge.schedules.classes = 42 ∧ judge.schedules.terms.rows ≤ 2 ^ 20 ∧ judge.schedules.terms.vocabulary ≤ 2 ^ 20 ∧ 0 < judge.settings.length := by
  have k := (Says.Judging.parts judge.accepted).2.2; simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at k
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair judge.schedules.unfed judge.layout) Lineup.length_members.1
  have x : P.ends.toTerms = judge.schedules.terms := ((flat_facts _ _ k.1.1.1).1.2.1.2.1 P m).1; have o := (k.1.1.2.2 P m).1
  obtain ⟨⟨-, -, -, _, _⟩, _, ⟨-, -, _, _, -⟩, -⟩ := o.1.1
  exact ⟨(Single.sized_flat k.1.1.1).1, by rw [← x]; omega, by rw [← x]; omega, o.2.1.1⟩
theorem relation_iff (w : judge.Weights) (r : ClientRequest) : judge.kernel.relation w () r.prompt r.output ↔ judge.Asked r := by
  obtain ⟨c, rows, words, -⟩ := sizes judge; obtain ⟨_, p, o⟩ := r
  refine ⟨fun ⟨a, b, _⟩ => ⟨a.2, fun x m => ?_⟩, fun ⟨a, b⟩ => ⟨⟨by obtain ⟨_, m, -⟩ := w.2.2.1.1; simpa using (List.getElem?_eq_some_iff.1 m).1, a⟩, ?_, fun _ _ => ?_⟩⟩
  · obtain _ | ⟨c, p⟩ := p; · cases m
    cases a.2.1; exact (List.mem_cons.1 m).elim (· ▸ by decide) fun m => (of_decide_eq_true b).2.2 x (by simp [m])
  · obtain _ | ⟨c', p⟩ := p; · cases a.1
    cases a.1; have len := a.2.1.2.2.2.2.2; have := a.2.1.1
    simp only [request, Request.length, List.length_append, List.length_drop, List.length_cons] at len this
    refine decide_eq_true ⟨nofun, (by decide : 20 < 42).trans_eq c.symm, ?_⟩
    simp only [List.tail_cons, List.cons_append, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨by split_ifs at len <;> omega, by split_ifs at len <;> omega, fun x m => b x (.tail _ m), fun x m => by have := a.2.1.2.2.2.1 x (List.mem_append_right _ m); omega⟩
  · show ((judge.schedules.terms.inputs judge.schedules.own p o : Option (ℕ → Leaves (ZMod p128))).map _).isSome; simp [Terms.inputs, a.2.1]
theorem linked_at (h cc p o) (π : Proof) (evidence) : let P := judge.protocols.linked ()
    (judge.bitCheck.check cc p o π).evaluate h = decide ((Check.at (endRule.on h) (P.checkLinked P.links false cc.1 p o π.2.1 π.2.2)).isSome ∧ π.2.1.safeguardCommitment = cc.2) ∧
    Provider.readings judge h cc π evidence = fun slot => ((Check.at (endRule.on h) (P.bitCheckLinked P.links cc { π.2.1 with client := [] } π.2.2 evidence)).bind (·.lookup slot)).map ((), ·) :=
  ⟨(evaluate_underRule ..).trans (evaluate_bind ..), (evaluate_underRule ..).trans ((evaluate_bind ..).trans (congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map ((), ·)) (read_linked (judge.protocols.linked ()) ..)))⟩
variable {judge} (provider : judge.Provider)
theorem offered : type_of% (Says.Judging.offered judge.accepted provider.accepted provider.meets) := Says.Judging.offered judge.accepted provider.accepted provider.meets
theorem serves : Serves provider.compiled provider.simulators judge.zeroKnowledgeError :=
  have ⟨a, b⟩ := (offered provider).1 provider.batchLimit (min_le_left ..) (2 ^ 64) (2 ^ 64)
  have small := (add_le_add_left (b (2 ^ 64 + (1 + provider.batchLimit))) _).trans (Final.Proof.tiers ⟨judge.toFiles, none, false⟩ (min_le_right ..))
  have k := a.serves
  ⟨k.1, fun s w run => ⟨(k.2 s w run).1.trans small, (k.2 s w run).2⟩, k.3, fun s w run => ⟨(k.4 s w run).1.trans small, (k.4 s w run).2⟩⟩
theorem plain_at (h cc p o f evidence) : let A := provider.compiled.bitCheck () false
    (judge.bitCheck.check cc p o ((), f, none, none)).evaluate h = (A.check cc p o f).evaluate h ∧ Provider.readings judge h cc ((), f, none, none) evidence = fun slot => ((A.read cc (A.shared f) evidence).evaluate h slot).map ((), ·) := by
  obtain ⟨b, c⟩ := linked_at judge h cc p o ((), f, none, none) evidence
  have k {β} := Final.Proof.unlinked (judge.protocols.linked ()) (fun _ _ k => if_neg k) _ rfl (fun _ _ k => if_neg k) (β := β) (endRule.on h)
  have one := congrArg Option.isSome (show Check.at _ ((judge.protocols.linked ()).checkLinked _ false cc.1 p o f (none, none)) = Check.at _ ((judge.protocols.linked ()).checkClient false cc.1 p o f) from k _ _ _ rfl)
  refine ⟨b.trans ?_, c.trans ?_⟩
  · rw [one]; symm; exact (evaluate_underRule ..).trans (evaluate_bind ..)
  · rw [show Check.at _ ((judge.protocols.linked ()).bitCheckLinked _ cc _ (none, none) evidence) = Check.at _ ((judge.protocols.linked ()).bitCheck cc { f with client := [] } evidence) from k cc _ _ rfl]
    refine congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map ((), ·)) (.symm ?_); exact (evaluate_underRule ..).trans (evaluate_bind ..)
theorem opens {s w h c c'} (k : judge.kernel.Opens provider.planned provider.tables (w, s) (endRule.on h) c c') : Provider.Opens s w h (c, c') :=
  let ⟨⟨r, a⟩, b⟩ := k; let ⟨t, b⟩ := b ()
  ⟨⟨((judge.kernel.staff provider.planned provider.tables).randomness r, ((judge.kernel.lots provider.planned).salts r).1), (a ()).trans (evaluate_underRule ..).symm⟩, (t.1, t.2.1), b.trans (evaluate_underRule ..).symm⟩
theorem served (s w hash) (view : ServiceView interface) (clients : provider.compiled.ServesClients s w hash view) (bitsRead : provider.compiled.ServesBits s w hash view) : Provider.Served s w hash view := by
  refine ⟨opens provider ⟨clients.1.imp fun _ a m => (a m).trans (evaluate_underRule ..), fun m => (bitsRead.1 m).imp fun _ a => a.trans (evaluate_underRule ..)⟩, fun i file packages at' => ?_⟩
  have e := bitsRead.2 i () file _ at'
  refine ⟨fun part m => ?_, fun member proof m => ?_⟩
  · obtain ⟨x, y, z, k, -⟩ := e.2 part m
    obtain ⟨⟨f, ev⟩, rfl, q⟩ := Option.bind_eq_some_iff.1 z
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
    exact ⟨_, _, rfl, fun slot lt => by rw [(plain_at provider hash _ [] [] ..).2]; exact Option.isSome_map.trans (k slot lt)⟩
  split <;> rename_i fit <;> rw [← relation_iff judge w] at fit; swap; · exact ((if_neg fit).mp (clients.2 () file _ (List.mem_of_getElem? at') _ _ m)).2
  refine ⟨(plain_at provider hash _ _ _ _ []).1.trans (e.1 _ _ ⟨m, fit⟩), ?_⟩
  rintro _ ev ⟨f, rfl, m'⟩
  obtain ⟨_, _, z, -, q⟩ := e.2 _ m'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj z)
  obtain ⟨a, r, b, c⟩ := q _ _ ⟨m, fit⟩
  exact ⟨congrArg ((), ·, none, none) a, ((), r), by rw [(plain_at provider hash _ [] [] ..).2]; exact congrArg _ b, right judge w s _ _ ((), r) c⟩
theorem tells_eq (s w) : judge.kernel.tells provider.tables (w, s) = Provider.leakWithBits s w := funext fun ⟨(), _⟩ => by
  simp only [Spun.tells, Spun.reports, provider.verdicts, relation_iff]; rfl
theorem servedLinked {budget s w hash view} (k : judge.kernel.Shows provider.planned provider.tables (provider.plans.links judge.schedules.pair) () provider.trees (w, s) budget (endRule.on hash) view) :
    Provider.ServedWithLinks budget s w hash view := by
  obtain ⟨first, m, a, b, c, d⟩ := k
  refine ⟨first, m, opens provider a, b, (c · ()), fun i file packages e => ?_⟩
  obtain ⟨⟨_, evidence, reports⟩, ⟨rfl, empty, same, v, read, all⟩, parts⟩ := d i _ e
  dsimp only at *
  have held (client) : let x := besideSetup (first.weights, first.safeguardWeights) { file.1 with client }; let y := besideSetup (first.weights, first.safeguardWeights) file.1
      ({ x.1 with client := [] }, x.2) = y ∧ x.1.client = client ∧ x.1.safeguardCommitment = first.safeguardCommitment := by
    unfold besideSetup; rw [← empty, ← same]; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  have reads (slot) (lt : slot < judge.schedules.slots) : Provider.readings judge hash (view.commitment, first.safeguardCommitment) ((), besideSetup (first.weights, first.safeguardWeights) file.1) evidence slot = some ((), v slot) := by
    rw [(linked_at judge hash _ [] [] _ evidence).2]; dsimp only
    have := congrArg Prod.fst (held file.1.client).1; dsimp only at this; erw [this, read]
    refine congrArg (Option.map _) (show List.lookup slot ((List.range judge.schedules.slots).map _) = some _ from ?_)
    have := List.mem_range.2 lt; revert this; induction List.range _ <;> simp_all [List.lookup_cons]; rename_i ih; rintro (rfl | h); simp; split <;> simp_all
  refine ⟨evidence, reports, parts, fun slot lt => by rw [reads slot lt]; rfl, fun member slot own m => ?_⟩
  have g := all _ slot own m
  split <;> rename_i fit <;> rw [← relation_iff judge w] at fit; swap; · erw [if_neg fit] at g; exact g
  erw [if_pos fit] at g; obtain ⟨⟨lt, -⟩, isRight, client, o, n, yes⟩ := g
  refine ⟨client, o, (linked_at judge hash _ _ _ _ []).1.trans (decide_eq_true ⟨congrArg Option.isSome yes, (held client).2.2⟩), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨congrArg ((), ·) ((held client).1.trans (held file.1.client).1.symm), ((), v slot), ?_, right judge w s _ _ ((), v slot) isRight⟩
  exact (congrArg _ ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) (held client).2.1).trans n)).trans (reads slot lt)
end Proof
variable {judge : Judge} (provider : judge.Provider) (safeguard : judge.Safeguard) (weights : judge.Weights)
/-- **4 for a judge**, on one copy and with renewals; the request for a text with room is of the form that is proved. -/
theorem completeness [Lifetime] : (HoldsInEveryRun (provider.service safeguard weights) provider.limits (Provider.Served safeguard weights) ∧ ∀ budget, provider.Renews budget →
      HoldsInEveryRun (provider.serviceWithLinks budget safeguard weights) provider.limitsWithLinks (Provider.ServedWithLinks budget safeguard weights)) ∧
    ∀ start text client, 2 ≤ text.length → judge.HasRoom start text → judge.Asked ⟨client, (judge.asking start text).1, (judge.asking start text).2⟩ := by
  refine ⟨⟨?_, fun budget renews => ?_⟩, fun start text _ two room => ?_⟩
  · have same {I : Interface} (view : ServiceView I) : view.onRequests (fun _ => id) = view := by simp [ServiceView.onRequests]
    have k := Proof.serves provider; rw [← show provider.compiled.limits = provider.limits from congrArg (Limits.mk · _ _ _) provider.admits]
    exact fun run hash view seen => Proof.served provider _ _ hash view (Eq.mp (congrArg _ (same _)) (k.complete _ _ run hash view seen)) (Eq.mp (congrArg _ (same _)) (k.completeForBits _ _ run hash view seen))
  · have k := (((Proof.offered provider).2 renews.1 budget renews.2.1 renews.2.2.2 Lifetime.turns (2 ^ 64) (2 ^ 64)).1.runs (weights, safeguard)).1
    erw [provider.admits] at k; exact fun run hash view seen => Proof.servedLinked provider (k run hash view seen)
  obtain ⟨-, -, words, some⟩ := Proof.sizes judge; replace room := room.valid; have all := room.2.2.2.1
  have len : (KL.Judge.room judge.schedules.terms.start judge.settings.length).length = judge.settings.length := by simp [KL.Judge.room]; omega
  refine ⟨⟨rfl, room, by simp [Entry.Judge.asking, Entry.Judge.words, Entry.Judge.renamed, request, Behind.joined, len]; omega, by simp [Entry.Judge.asking, Entry.Judge.words, request, Behind.joined, List.take_left' len]⟩, fun x m => ?_⟩
  rw [← List.take_append_drop 10 (Prod.fst _)] at m
  exact (List.mem_append.1 m).elim (by clear m; revert x; simp [Entry.Judge.asking, Entry.Judge.words, Behind.joined]) fun m => (all x (List.mem_append_left _ m)).trans_le (words.trans (by decide))
omit provider safeguard weights
/-- **Behind klq's yes** on a judge's texts there are secrets, a provider with these plans, a renewal at least, and a text with room. -/
theorem plansChecker_givesProvider {pin texts plans report} (read : papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout)
    (runs : Klp.judged judge.certificates judge.oneTimeNames judge.batchNames plans pin texts judge.statement = some report) (yes : report.said) :
    Nonempty (judge.Weights × judge.Safeguard) ∧ (∀ start, ∃ text, 2 ≤ text.length ∧ judge.HasRoom start text) ∧ ∃ provider : judge.Provider, provider.plans = plans ∧ provider.batchLimit = min report.serves (2 ^ 15) ∧ 2 ^ 13 ≤ report.serves ∧
      1 ≤ report.links ∧ ∀ budget : LinkBudget, budget.links ≤ min report.links (2 ^ 15) → budget.batches ≤ report.serves → provider.Renews budget := by
  simp only [Klp.judged, pinned, read.1, read.2, Option.ite_none_right_eq_some, Option.some.injEq] at runs; obtain ⟨-, rfl⟩ := runs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at yes; obtain ⟨ok, links, some, room⟩ := yes
  obtain ⟨⟨x⟩, k⟩ := Says.Judging.provides judge.accepted ok (fun _ => True) trivial; obtain ⟨W, a, b, c, -⟩ := k x
  refine ⟨⟨x⟩, fun start => ⟨[judge.schedules.terms.start.getD 0, 0], le_rfl, ?_⟩, ⟨plans, ok, W, a, funext₂ fun _ _ => propext ((b ..).trans (and_iff_left trivial)), funext₂ c⟩, rfl, rfl,
    of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).1).2, some, fun _ x y => ⟨links, (Nat.mul_le_mul_right _ (le_min_iff.1 x).1).trans (Nat.div_mul_le_self ..), (le_min_iff.1 x).2, y⟩⟩
  revert room; unfold HasRoom Entry.Judge.Room Entry.Judge.asking Entry.Judge.renamed Entry.Judge.within; dsimp only; cases start <;> cases judge.schedules.terms.start <;> exact id
end KL.Final.Judge
