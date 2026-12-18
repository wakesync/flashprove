-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSealed.lean: statements 4 to 6 for one setup whose files are first sealed under the hash function of the game, under keys. After KL/FinalKeyedServe and KL/FinalSealedArgument. -/
import KL.FinalKeyedServe
import KL.FinalKeyedAny
import KL.WholeSealed
import KL.GlueSealed
import KL.RecastAfter
noncomputable section
namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference
section
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (X : Sealing modes) (Fit : Mode → ClientRequest → Prop) (score : Mode → ClientRequest → Option ℕ) (slots : Mode → ℕ) (IsVerdict : Mode → List Token → List Token → ℕ → Prop) (hash : Hash)
def verify (commitment : Commitment) (prompt output : List Token) (proof : X.Proof) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule do pure (← (X.check false commitment prompt output proof).run).isSome
open Classical in
/-- An ask gets the openings of all slots, which can be read; under Service.withBits the service makes this ask itself. Each request that fits has a score, its proof is accepted at it, and the bit check of the batch reads the request's verdict off its slot; any other gets no proof. -/
def Batches (first : ProofFiles) (view : ServiceView (sealedProofs Mode Tag ℕ)) : Prop := let commitments := (view.commitment, first.safeguardCommitment); let bitCheck := (X.bitCheck false).underRule endRule
  ∀ index places file packages, view.batches[index]? = some (places, file, packages) → let proof := X.proofOf first places file.1; let shared := file.2.1
    ∃ evidence reports, let readings := (bitCheck.read commitments (bitCheck.shared (proof shared)) evidence).evaluate hash
      (∀ part, (index, (), part) ∈ view.parts → part = some (shared, evidence, reports)) ∧ (∀ slot < slots places, (readings slot).isSome) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if Fit places member then
        ∃ client ∈ own, ∃ scoreClass ∈ score places member, let prompt := scoreClass :: member.prompt; let mine := proof { shared with client }
          (X.verify commitments.1 prompt member.output mine).evaluate hash = true ∧ (bitCheck.check commitments prompt member.output mine).evaluate hash = true ∧
          bitCheck.shared mine = bitCheck.shared (proof shared) ∧ ∃ verdict, readings (bitCheck.slot mine) = some (places, verdict) ∧ IsVerdict places prompt member.output verdict
      else own = none
end
end KL.Paths.Sealing
theorem VerifiableInference.ZeroKnowledgeBy.mono' {I : VerifiableInference.Interface} {A B} {sim : VerifiableInference.ServiceSimulator I A B} {s leak limits ε ε'} (k : VerifiableInference.ZeroKnowledgeBy sim s leak limits ε) (le : ε ≤ ε') :
    VerifiableInference.ZeroKnowledgeBy sim s leak limits ε' := fun run => (k run).imp_left (·.trans le)
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Paths
variable (S : Spun p128) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode × Tag) (trees : ℕ) (x : Names S.Mode) (n : ℕ)
/-- The programs under other bytes, with a tag behind so many of them. -/
abbrev under : Spun p128 := (S.named x).tagged n
def firstTagged : S.Mode × Tag → Protocol S.model.Weights S.Bare ℕ := (S.under x n).firstAt H
def dressedTagged : Honest (T := Spun.dressedTypes (S.tagged 0) H) (S.firstTagged H x n) S.Secrets (fun _ => S.Reel H × Salts) ℕ := (S.under x n).dressed H ((W.named x).tagged n) first trees
def laterTagged : LinkStrategies (T := Spun.dressedTypes (S.tagged 0) H) (S.firstTagged H x n) S.Secrets (fun _ => S.Reel H × Salts) := (S.under x n).later H ((W.named x).tagged n) L first trees
def modesAt : Modes (S.Mode × Tag) S.model.Weights S.Bare ℕ := (S.named x).taggedModes n S.bareKinds id
def sealingAt (frame : Bytes) : Sealing (S.modesAt x n) := (S.named x).sealing n frame S.bareKinds id
theorem linkedTagged (m) : (⟨S.firstTagged H x n m, (S.laterTagged H W L first trees x n).links m⟩ : LinkedProtocol _ _ _) = (S.modesAt x n).linked (Equiv.refl _ m) := rfl
abbrev indexingAt (frame : Bytes) (some : S.Mode) : Indexing S.Mode Tag := ⟨_, (S.sealingAt x n frame).make some, fun made _ => made⟩
abbrev addingAt (frame : Bytes) (some : S.Mode) := (S.sealingAt x n frame).recast (S.indexingAt x n frame some) (.refl _) ℕ
variable {S H W L} {W₀ : S.Witnesses} {y : S.Secrets} (first₀ : S.Mode × Tag) {round all certs tails} (c : S.Vouched round all) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits W y) (F : S.Formed) (free : H.unkeyed)
omit first trees n first₀ in
theorem formedNamed (F : S.Formed) : (S.named x).Formed := ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8⟩
include F in
theorem honestAt (frame h first mode) : (S.sealingAt x n frame).Honest h (((S.sealingAt x n frame).make first).evaluate h) mode := Guarded.Formed.honest (formedNamed x F) _ _ _ _ h first mode
include c F
theorem cheapAt (frame) (calls : S.calls ≤ 2 ^ 48) : (∀ first, ((S.sealingAt x n frame).make first).asExperimentStep.QueryBound (2 ^ 48)) ∧ ∀ made cs mode files links, ((S.sealingAt x n frame).paste made cs mode files links).asExperimentStep.QueryBound (5 * 2 ^ 47 + 4) := by
  have F := formedNamed x F; have v : (S.named x).Vouched round all := c.renamed ..; have n := (S.named x).index.length_pieces
  replace calls : (S.named x).queries + (S.named x).guard.queries + 2 * (S.named x).index.counts.sum ≤ 2 ^ 48 := calls
  exact ⟨fun _ => FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_indexer F _ _) (by omega)),
    fun _ _ _ _ _ => FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_paste F _ _ _ _ v.passes ..) (by show 2 * ((S.named x).queries + (S.named x).guard.queries + 2 * (S.named x).index.counts.sum) + _ + _ ≤ _; omega))⟩
theorem addsAt (frame some) (calls : S.calls ≤ 2 ^ 48) : (S.addingAt x n frame some).Asks (2 ^ 48) (5 * 2 ^ 47 + 4) := Sealing.asks ((cheapAt x n c F frame calls).1 _) (cheapAt x n c F frame calls).2
include h own free
theorem readyTagged : (S.under x n).Vouched round all ∧ (S.under x n).Planned H ((W₀.named x).tagged n) certs tails ∧ (S.under x n).MeetsAt H (W₀.admits ·.1) ((W.named x).tagged n) y :=
  have F := formedNamed x F; ⟨vouched_tagged (c.renamed ..) F.free F.none, (h.named _).tagged F.free free, (own.named x).tagged F.free free⟩
theorem foundTagged (batches queries bitChecks) : let A := S.under x n; HoldsInEveryRun ((A.dressed H ((W.named x).tagged n) first trees).service y) ⟨(W₀.admits ·.1), batches, queries, bitChecks⟩ fun h u => SearchesFind h →
    ∃ one ∈ u.published.head?, A.Opens H ((W₀.named x).tagged n) y h u.commitment one.safeguardCommitment ∧ ∀ i z, u.batches[i]? = some z → OnFiles u.published z.2.1.1 ∧
      ∃ bitCheck, KL.Passes (A.dressed H ((W.named x).tagged n) first trees) (A.later H ((W.named x).tagged n) L first trees) y (A.IsRight · y.1.1 y.2.1) h u.commitment one z bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck := by
  obtain ⟨c', k, o⟩ := readyTagged x n c h own F free
  intro A; let V := (W.named x).tagged n
  refine Sealing.alone_serves (honest := A.dressed H V first trees) (A := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40) (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) fun hash r finds full => ?_
  have at' mode := started (S := A) (W := V) first trees hash y mode r
  have d mode := (release_commitments (h := hash) (c := (A.dressed H V first trees).committers mode y r)).imp_right (· _ rfl)
  have one mode tape full' := Own.written_first (S := A) (L := L) first trees c'.passes k.plans (settled c') o k.meets.totals ⟨fun s => (c'.forces s).2.2, c'.blind⟩ k.sizes.2 hash finds mode r tape ⟨full, full'⟩
  have files mode q names := (prove_files (h := hash) _ ((A.dressed H V first trees).committers mode y r) q names 0).2.2
  have on mode tape texts names : OnFiles (((A.dressed H V first trees).release first y r).evaluate hash).2 (((A.dressed H V first trees).prove mode y r tape texts names).evaluate hash 0).1 := on_files rfl rfl rfl
  simp only [at'] at d files
  have start : ((A.dressed H V first trees).release first y r).evaluate hash = _ := evaluate_bind ..
  generalize DeterministicOracleAlgorithm.evaluate hash ((A.firstAt H first).release _) = made at d files start
  intro made'
  have e : made' = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) := start
  refine ⟨_, congrArg (·.2.head?) e, ⟨⟨r, fun mode => (congrArg Prod.fst e).trans ((d mode).1.trans ?_)⟩, fun mode => ⟨(_, ⟨_, fun i => (full (4 + i.1, i.2)).trans (by simp [zeroSalts, littleEndian])⟩), (d mode).2⟩⟩, fun mode tape requests full' admits => ⟨?_, on ..⟩⟩
  · exact congrArg (fun s => ((A.firstAt H mode).model.commit A.index.pieces y.1 (A.model.tailOf _ r.1.1 0, s)).evaluate hash) (congrArg Subtype.val (dif_pos full : CodeToy.Argument.fill 32 r.2 = _)).symm
  · rw [e, (d mode).1]; exact one mode tape full' requests admits _ _ (files ..)
theorem linkedFrom {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (more turns queries bitChecks) :
    let trees := max S.forest S.atLink.forest
    Sealed.FromTables (I := Final.turnsAt (S.Mode × Tag)) more (fun T => ((S.dressedTagged H W₀ first₀ trees x n).linkingSimulator (S.laterTagged H W₀ L first₀ trees x n) T).within budget)
      (((S.dressedTagged H W first trees x n).linkingService (S.laterTagged H W L first trees x n) y).within budget) (leakWithLinks fun batch => S.tells W y ⟨batch.mode.1, batch.members⟩)
      (Limits.withLinks ⟨(W₀.admits ·.1), turns, queries, bitChecks⟩) (S.linkError H ε budget turns (queries + more)) :=
  have r := readyTagged x n c h own F free
  hidesFromLinkedBy (S := S.under x n) first first₀ r.1 r.2.1 r.2.2 more turns queries bitChecks (PairLinks.passes_named _ _ links) (hopes_named (x := x) hopes) rare room
theorem onceFrom (more m q a) : Sealed.FromTables (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) more ((S.dressedTagged H W₀ first₀ S.forest x n).simulator ·) ((S.dressedTagged H W first S.forest x n).service y)
    (fun batch => S.tells W y ⟨batch.mode.1, batch.members⟩) ⟨(W₀.admits ·.1), m, q, a⟩ (S.leakError H (up tails.count) m (q + more)) := by
  obtain ⟨c, h, own⟩ := readyTagged x n c h own F free; let A := S.under x n
  obtain ⟨⟨u, e⟩, form⟩ := Band.laidHides (S := A) first₀ c.passes h.plans (settled c) (two_meets h own) h.hopes h.overflow le_rfl h.sizes.1 (sizes := A.toPair.sizes) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ le_rfl
  have := Sealed.core (honest := (two ((W.named x).tagged n) ((W₀.named x).tagged n) y).dressed H first₀ A.forest) (limits := ⟨_, m, q, a⟩) (x := (_, y)) u e form rfl rfl more
  exact this
end KL.Spun
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve HashCore.F128
open scoped ENNReal Classical
namespace PublicFiles
variable (files : PublicFiles) (bytes : Seal)
abbrev modesUnder : Modes (files.Places × Tag) files.Weights files.Safeguard ℕ := files.kernel.modesAt (files.names bytes) bytes.batch.length
/-- Check, key and indexer of the sealed files, over the places of the files. -/
def sealingUnder : Sealing (files.modesUnder bytes) := files.kernel.sealingAt (files.names bytes) bytes.batch.length bytes.indexFrame
end PublicFiles
abbrev Setup.indexingUnder (setup : Setup) (bytes : Seal) : Indexing setup.Places Tag := setup.kernel.indexingAt (setup.names bytes) bytes.batch.length bytes.indexFrame (Proof.facts setup).2.1.some
abbrev Setup.addingUnder (setup : Setup) (bytes : Seal) := setup.kernel.addingAt (setup.names bytes) bytes.batch.length bytes.indexFrame (Proof.facts setup).2.1.some
def noBytes : Seal := ⟨[], [], [], [], [], [], [], none⟩
namespace Provider
variable {setup : Setup} (provider : Provider setup) (sealer : RandomizedOracleAlgorithm Seal) (bytes : Seal) (budget : LinkBudget)
abbrev taggedUnder (tables : setup.kernel.Witnesses) (trees : ℕ) := setup.kernel.dressedTagged provider.planned tables (provider.somePlaces, someTag) trees (setup.names bytes) bytes.batch.length
abbrev renewingUnder (tables : setup.kernel.Witnesses) (trees : ℕ) := setup.kernel.laterTagged provider.planned tables (provider.plans.links setup.schedules.pair) (provider.somePlaces, someTag) trees (setup.names bytes) bytes.batch.length
end Provider

/-! ## Proofs -/

namespace Keyed.Proof
open Final.Proof
variable {setup : Setup} (formed : setup.Formed) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) (bytes : Seal) {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
include formed
theorem cheapUnder : (∀ first, ((setup.sealingUnder bytes).make first).asExperimentStep.QueryBound (2 ^ 48)) ∧ ∀ made cs mode files links, ((setup.sealingUnder bytes).paste made cs mode files links).asExperimentStep.QueryBound (5 * 2 ^ 47 + 4) :=
  Spun.cheapAt _ _ (checked setup.accepted).1 formed _ (checked setup.accepted).2.1
end Keyed.Proof
end KL.Final
