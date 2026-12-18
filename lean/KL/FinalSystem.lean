-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSystem.lean: the definitions under the final statements, for every line-up, with whole or shared slots, links or none, and the stock safeguard or a statement's own. -/
import KL.Single
import KL.CompileModes
import KL.LinkTop
import KL.CardsListed
import KL.CardsMenu
import KL.CardsToldHide
import KL.CardsToldMore
import KL.IndexNamed
import KL.Lifetime
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped ENNReal Classical

/-! ## Public files -/

structure Files where
  schedules : Papers
  certificates : Run.Proofs
  layout : Bridge.Setup
  (oneTimeNames batchNames : List Named)
/-- The public files, with the two choices that they are checked under. They are fixed before the hash function. -/
structure PublicFiles extends Files where
  /-- A statement that picks detectors, a policy or shown bits, with its settings. -/
  further : Option (Says.Further × String)
  /-- Requests share slots. -/
  shared : Bool
/-- Files that tie a renewed copy of the weights, of the safeguard, or of both to the commitments. -/
abbrev Links : Type := Option ByteArray × Option ByteArray
def Links.files (links : Links) : LinkFiles := (links.1.map L, links.2.map L)
namespace PublicFiles
variable (files : PublicFiles)
/-- The checks of the public files. -/
def ahead : Unit → Option Ready := match files.further with
  | none => (bif files.shared then Cards.Thin.Packed.ahead else Cards.Thin.ahead) files.schedules files.certificates files.layout files.oneTimeNames files.batchNames
  | some (settings, text) => settings.ahead files.schedules files.layout files.oneTimeNames files.batchNames text files.certificates files.shared
def Accepted : Prop := (files.ahead ()).isSome
/-- The program's further checks: check matrices come from a closed list, the index is the one that the frame names (behind an open door it only reads few files), a class's listed shapes pass their check, and tokens are drawn in one race. -/
def Listed (index : Prop := (dataOf files.schedules).length ≤ 32 ∧ (files.schedules.part.door.lets True ∨ indexTied files.schedules)) : Prop := KL.Listed.listed files.schedules files.certificates ∧ index ∧
  Cards.shapeFaults files.schedules files.layout ++ Cards.estates files.schedules files.layout = [] ∧ files.schedules.terms.heats = 0
end PublicFiles
/-- Public files that the verifier accepts. -/
structure Setup extends PublicFiles where
  accepted : toPublicFiles.Accepted
  listed : toPublicFiles.Listed
instance : CoeOut Setup PublicFiles := ⟨Setup.toPublicFiles⟩
/-- **The executable verifier**: a decision for each client, and the verdicts of the slots. The places say where each request begins; it reads them only if slots are shared.
The program runs it only on files that pass the further checks (KL/FinalEntry: yes_givesSetup). -/
def executableVerifier [SlotsRead] (files : PublicFiles) (log : Bool) (commitment safeguardCommitment : Commitment) (places : ByteArray) (shared : Shared) (links : Links) :
    List Client → List ByteArray → List Bool × Option (List (ℕ × ℕ)) :=
  if files.shared then packedOn files.schedules files.ahead log commitment safeguardCommitment places shared links
  else if links = (none, none) then plainOn files.schedules files.ahead log commitment safeguardCommitment shared
  else linkedOn files.schedules files.ahead log commitment safeguardCommitment shared links

noncomputable section
namespace PublicFiles
variable (files : PublicFiles)

/-! ## Weights, valid outputs, verdicts -/

/-- The functions of the line-up, one for each branch. -/
def functions : List Player := pair files.schedules files.layout
/-- The formats of weights and safeguard, and the claims as the protocol states them. -/
def meaning : Meaning := match files.further with
  | none => pairMeaning files.schedules files.layout
  | some (settings, _) => settings.meaning files.schedules files.layout
/-- A vector in the format of the branch that it names. Under a further statement its one-time rules have a witness. -/
def Weights : Type := {vector : List ℕ → ZMod p128 // clip files.schedules.pair.shape vector = vector ∧ files.meaning.Format vector}
def Safeguard : Type := {vector : List ℕ → ZMod p128 // clip files.schedules.pair.bare vector = vector ∧ files.meaning.Shaped vector}
variable {files} in
/-- The function of the branch that the weights name. -/
def Weights.function (weights : files.Weights) : Option Player := files.functions[files.layout.branch weights.1]?
variable {files} in
def Weights.tensors (weights : files.Weights) : Spec.Tensors := files.layout.at .weight weights.1 weights.1
variable {files} in
def Safeguard.tensors (safeguard : files.Safeguard) (weights : files.Weights) : Spec.Tensors := files.layout.at .guard weights.1 safeguard.1
/-- The prompt's words are the class, eight words of the seed, the temperature and the tokens. -/
def WellFormed (prompt output : List Token) : Prop :=
  (request prompt output).scoreClass < 42 ∧ (∀ word ∈ prompt.tail, word < 2 ^ 32) ∧
  (request prompt output).Valid { files.schedules.terms with rows := Single.rows files.schedules files.layout }
/-- **The relation**: the gaps of the output under the weights' function are within the class of the prompt. -/
def ValidOutput (weights : files.Weights) (prompt output : List Token) : Prop :=
  files.WellFormed prompt output ∧ ∃ function ∈ weights.function,
    (request prompt output).ScoredBy ((request prompt output).gaps (function.sampler weights.tensors))
/-- The token that the function draws after the seed, the temperature and the tokens. -/
def nextToken (weights : files.Weights) (words : List Token) : Option Token :=
  weights.function.map (·.sampled weights.tensors words)
/-- The statement fixes no part of this branch's weights. Void: see unfixed. -/
def Unfixed (branch : ℕ) : Prop := ∀ further ∈ files.further, (further.1.fixesAt branch).idle
/-- That holds of all files. -/
theorem unfixed (branch) : files.Unfixed branch := fun _ _ => rfl
/-- The length of a classifier's prompt; a classifier goes by a further statement. -/
def classifier : Option ℕ := files.further.bind fun _ => files.schedules.terms.prompted
def IsWholeVerdict (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) (verdict : ℕ) : Prop :=
  ∃ function ∈ weights.function, function.branch.IsRight weights.tensors (safeguard.tensors weights) prompt output verdict
/-- The whole verdict or, with a classifier, that with one more bit under the highest: whether the answer on the same text behind the committed prompt isn't the classifier's token (Behind.ninth; the question's token unless the terms name another). -/
def IsFullVerdict (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) (verdict : ℕ) : Prop :=
  ∃ function ∈ weights.function, (Behind.sense files.classifier function.ends function.branch).IsRight weights.tensors (safeguard.tensors weights) prompt output verdict
/-- The bits of a verdict that are revealed. -/
def shown (verdict : ℕ) : ℕ := match files.further with
  | none => verdict
  | some (settings, _) => settings.share settings.place verdict
theorem full_eq (plain : files.classifier = none) : files.IsFullVerdict = files.IsWholeVerdict := by unfold IsFullVerdict IsWholeVerdict; rw [plain]; rfl
def IsVerdict (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) (verdict : ℕ) : Prop :=
  (files.further.isSome → (request prompt output).Valid files.schedules.terms) ∧ ∃ whole, files.IsFullVerdict weights safeguard prompt output whole ∧ verdict = files.shown whole

/-! ## The protocol and its compilation -/

/-- The schedules, read as one proof system, or as one for each choice of places that fits. -/
def kernel : Spun p128 :=
  let chosen := bif files.shared then files.schedules.packed files.meaning else files.schedules.guarded files.meaning
  { files.schedules.guarded files.meaning with
    Mode := chosen.Mode, describe := chosen.describe, batchData := chosen.batchData, inputs := chosen.inputs, unveil := chosen.unveil
    claim := fun _ => files.meaning.claim, IsRight := fun _ => files.meaning.IsRight }
abbrev Places : Type := files.kernel.Mode
def readPlaces : (files : PublicFiles) → ByteArray → Option files.Places
  | ⟨files, _, true⟩, bytes => files.schedules.pick bytes
  | ⟨_, _, false⟩, _ => some ()
abbrev types : ServiceTypes := files.kernel.kinds files.kernel.bareKinds id
/-- **The interactive oracle proof**: one-time proofs for weights and safeguard, and a proof of a batch for each choice of places. -/
abbrev iop : Iop.Family files.Places files.Weights files.Safeguard ℕ := files.kernel.strings
/-- Its trees, salts, files and proofs of work. -/
abbrev fileLayout : Iop.FamilyLayout files.Places ℕ ProofFiles := files.kernel.spun
def protocols : Modes files.Places files.Weights files.Safeguard ℕ := Iop.Family.modes (T := files.types) files.iop files.fileLayout
/-- A proof carries its places, and links or none. -/
abbrev Proof : Type := files.Places × ProofFiles × LinkFiles
def commit (weights : files.Weights) (randomness : files.protocols.model.Randomness) : DeterministicOracleAlgorithm Commitment :=
  (files.protocols.model.commit files.protocols.randomString weights randomness).underRule endRule
def safeguardPart : Committed files.protocols.Name files.Safeguard := files.protocols.safeguard.get rfl
def commitSafeguard (safeguard : files.Safeguard) (randomness : files.safeguardPart.Randomness) : DeterministicOracleAlgorithm Commitment :=
  (files.safeguardPart.commit files.protocols.randomString safeguard randomness).underRule endRule
def check (commitment : Commitment) (prompt output : List Token) (proof : files.Proof) : DeterministicOracleAlgorithm Bool := do
  pure (← ((files.protocols.linked proof.1).check false commitment prompt output proof.2).run).isSome
def verify (commitment : Commitment) (prompt output : List Token) (proof : files.Proof) : DeterministicOracleAlgorithm Bool := (files.check commitment prompt output proof).underRule endRule
/-- A sampler of the committer's randomness and a prover for one request. -/
abbrev Prover : Type := let Randomness := files.protocols.model.Randomness
  RandomizedOracleAlgorithm Randomness × (files.Weights → Randomness → List Token → List Token → RandomizedOracleAlgorithm files.Proof)
/-- **The argument system**: the compiler, applied to the interactive oracle proof at the places that a proof names. All parties read the hash function through the rule that ends a search for work. -/
def system (prover : files.Prover) : ArgumentSystem :=
  (compileAtAnyMode files.protocols (fun weights prompt => files.nextToken weights prompt.tail) prover.1 prover.2).underRule endRule
/-- The same at one class: prompts are written without it. -/
def systemAtClass (prover : files.Prover) (scoreClass : ℕ) : ArgumentSystem := behind (files.system prover) [scoreClass] files.nextToken
/-- The client's check under both commitments, and the bit check's reading. A reading is the batch's places with a verdict. -/
def bitCheck : BitCheck := (files.protocols.bitCheckLinked false).underRule endRule
def extractor : Commitment → QueryLog → Option files.Weights := Iop.Family.extractor (T := files.types) files.iop files.fileLayout
def safeguardExtractor : Commitment → QueryLog → Option files.Safeguard := Iop.Family.safeguardExtractor (T := files.types) files.iop files.fileLayout
def IsReading (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) (reading : files.bitCheck.Reading) : Prop :=
  files.IsVerdict weights safeguard prompt output reading.2
end PublicFiles
/-- **The Lean verifier**: the compiled verifier with BLAKE2b for the hash function. -/
def leanVerifier (files : PublicFiles) (commitment : Commitment) (prompt output : List Token) (proof : files.Proof) : Bool :=
  (files.verify commitment prompt output proof).evaluate blake2b
def leanBitsRead (files : PublicFiles) (commitments : Commitment × Commitment) (proof : files.Proof) (evidence : List Bytes) : ℕ → Option (files.Places × ℕ) :=
  (files.bitCheck.read commitments (files.bitCheck.shared proof) evidence).evaluate blake2b

/-! ## Errors -/

/-- After so many hash queries of the adversary and checks of proofs. The terms are for a lucky round, for each check, for collisions,
for the rule that ends a search for work, and for a public string at which a check matrix is poor. -/
def errorForMany (queries checks : ℕ) : ℝ≥0∞ :=
  queries / 2 ^ 128 + 23 * checks / 2 ^ 124 + collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + stringError
def soundnessError (queries : ℕ) : ℝ≥0∞ := errorForMany queries 1
/-- By the bound on the hash queries for a batch, 2^48 or 2^51. -/
def zeroKnowledgeError (files : PublicFiles) : ℝ≥0∞ := if tier files.schedules.pair = 2 ^ 48 then 1 / 2 ^ 148 else 1 / 2 ^ 146
def zeroKnowledgeErrorWithLinks [Lifetime] (files : PublicFiles) : ℝ≥0∞ := Lifetime.error (tier files.schedules.pair)

/-! ## The honest provider -/

namespace PublicFiles
variable (files : PublicFiles)
/-- The plans for the honest prover pass their check. -/
def Planned (plans : Scrolls) : Prop := match files.further with
  | none => bif files.shared then Cards.Thin.Packed.planned files.schedules files.certificates files.layout files.oneTimeNames files.batchNames plans (tier files.schedules.pair)
    else Cards.Thin.planned files.schedules files.certificates files.layout files.oneTimeNames files.batchNames plans (tier files.schedules.pair)
  | some (settings, _) => settings.planned files.schedules files.layout files.oneTimeNames files.batchNames files.certificates plans files.shared (tier files.schedules.pair)
/-- With whole slots, batches hold valid requests only, and with a classifier up to half as many. With shared slots, each valid request has room at its number. -/
def Admitted : (files : PublicFiles) → files.Places → List ClientRequest → Prop
  | ⟨files, _, true⟩, places, requests => requests.length ≤ files.schedules.slots ∧ Says.Further.placed files.schedules places (System.texts requests)
  | ⟨files, _, false⟩, _, requests => requests.length ≤ files.schedules.slots ∧ ∀ member ∈ requests, (request member.prompt member.output).Valid files.schedules.terms
/-- The verdict at a slot: on its text, which is empty at an empty slot, or with shared slots on the run of spans in which its number lies, so that it repeats at each span of a request. With a classifier an empty slot of the first half runs a fixed text (Says.Further.filler), and the later half has 0. -/
def wholeVerdict : (files : PublicFiles) → files.Places → files.Weights → files.Safeguard → List (List Token × List Token) → ℕ → ℕ
  | ⟨files, _, true⟩, places, weights, safeguard, texts, slot =>
    ((Says.Further.wholes files.schedules files.layout places)[files.layout.branch weights.1]?).elim 0 (· weights.tensors (safeguard.tensors weights) texts slot)
  | ⟨files, _, false⟩, _, weights, safeguard, texts, slot =>
    ((honests files.schedules files.layout)[files.layout.branch weights.1]?).elim 0 (·.verdict weights.tensors (safeguard.tensors weights) (texts.getD slot ([], [])))
/-- What is revealed at a slot: 0 where a classifier runs. -/
def shownAt (slot verdict : ℕ) : ℕ := if files.classifier.isSome ∧ files.schedules.slots / 2 ≤ slot then 0 else files.shown verdict
theorem shownAt_eq (plain : files.classifier = none) (slot) : files.shownAt slot = files.shown := funext fun _ => if_neg (by simp [plain])
abbrev interface : Interface := ⟨files.Places, List ProofFiles, Bytes, ProofFiles, Unit, ProofFiles × List Bytes⟩
/-- A turn is a batch or a renewal of both copies. -/
abbrev interfaceWithLinks : Interface := (proofsOnly files.Places (List ProofFiles) ℕ).withLinks (List ProofFiles)
end PublicFiles
/-- The provider's choices beside weights and safeguard: plans that pass their check, a rule to fill the prover's tables, the tokens that end a reply, and places with room for any one request. -/
structure Provider (setup : Setup) where
  plans : Scrolls
  accepted : setup.Planned plans
  tables : setup.kernel.Witnesses
  meets : setup.kernel.Meets (plans.plans setup.schedules.pair) tables
  admits : ∀ places requests, tables.admits places requests ↔ setup.Admitted places requests
  verdicts : ∀ places (weights : setup.Weights) (safeguard : setup.Safeguard) texts slot,
    tables.verdict places (weights, safeguard) texts slot = setup.shownAt slot (setup.wholeVerdict places weights safeguard texts slot)
  endTokens : ClientRequest → List Token
  somePlaces : setup.Places
  takesAnyOne : ∀ prompt output, setup.WellFormed prompt output → setup.Admitted somePlaces [⟨0, prompt, output⟩]
namespace Provider
variable {setup : Setup} (provider : Provider setup)
abbrev planned : PairPlans := provider.plans.plans setup.schedules.pair
def batchLimit : ℕ := min (provider.plans.serves setup.schedules.pair) (2 ^ 15)
/-- Clients send their prompts without a class. -/
def limits : Limits setup.Places :=
  { admits places requests := setup.Admitted places (requests.map (withClass 0)), batches := provider.batchLimit, queries := 2 ^ 64, parts := 2 ^ 64 }
def limitsWithLinks [Lifetime] : Limits (Option setup.Places) := Limits.withLinks { provider.limits with batches := Lifetime.turns }
abbrev firstClass (_ : setup.Weights) (member : ClientRequest) : ℕ := since (provider.endTokens member) member.output
/-- The first class at which the output is valid. Those that speak of the end are tried first if the output has an end token there. -/
def score (weights : setup.Weights) (member : ClientRequest) : Option ℕ :=
  ((List.range 42).rotate (provider.firstClass weights member)).find? fun scoreClass => setup.ValidOutput weights (scoreClass :: member.prompt) member.output
abbrev compiled : BitCheckedProofService := ruledBitCheck (setup.kernel.scoredService provider.planned provider.tables provider.batchLimit (2 ^ 64) (2 ^ 64) provider.firstClass)
/-- **The service**: it commits to weights and safeguard, scores each request, proves batches and answers the bit check. -/
def service (safeguard : setup.Safeguard) (weights : setup.Weights) : Service setup.interface := provider.compiled.service safeguard weights
/-- The plans for links pass their check, and the budget fits them. It counts renewals, and batches since the last one. -/
def Renews (budget : LinkBudget) : Prop := honestLinks setup.schedules provider.plans ∧ budget.links * Scrolls.reads setup.schedules.pair ≤ provider.plans.spare setup.schedules.pair ∧
  budget.links ≤ 2 ^ 15 ∧ budget.batches ≤ provider.plans.serves setup.schedules.pair
abbrev trees (_ : Provider setup) : ℕ := max setup.kernel.forest setup.kernel.atLink.forest
abbrev provers := setup.kernel.dressed provider.planned provider.tables provider.somePlaces provider.trees
abbrev renewals := setup.kernel.later provider.planned provider.tables (provider.plans.links setup.schedules.pair) provider.somePlaces provider.trees
/-- **The service that renews its copies.** -/
def serviceWithLinks (budget : LinkBudget) (safeguard : setup.Safeguard) (weights : setup.Weights) : Service setup.interfaceWithLinks :=
  (((provider.provers.linkingService provider.renewals (weights, safeguard)).within budget).underRule endRule).grading (setup.kernel.scores provider.firstClass weights)

variable (budget : LinkBudget) (safeguard : setup.Safeguard) (weights : setup.Weights) (hash : Hash) (commitments : Commitment × Commitment)
omit provider in
def Opens : Prop := (∃ randomness, commitments.1 = (setup.commit weights randomness).evaluate hash) ∧ ∃ randomness, commitments.2 = (setup.commitSafeguard safeguard randomness).evaluate hash
omit provider in
def readings (shared : setup.Proof) (evidence : List Bytes) := (setup.bitCheck.read commitments (setup.bitCheck.shared shared) evidence).evaluate hash
/-- The request has a score, the proof is accepted at it, and each bit check of the batch reads the request's verdict off its slot. -/
def Proved (member : ClientRequest) (proof : setup.Proof) (BitChecked : setup.Proof → List Bytes → Prop) : Prop :=
  ∃ scoreClass ∈ provider.score weights member, let prompt := scoreClass :: member.prompt
    (setup.verify commitments.1 prompt member.output proof).evaluate hash = true ∧ (setup.bitCheck.check commitments prompt member.output proof).evaluate hash = true ∧
    ∀ shared evidence, BitChecked shared evidence → setup.bitCheck.shared proof = setup.bitCheck.shared shared ∧
      ∃ reading ∈ readings hash commitments shared evidence (setup.bitCheck.slot proof), setup.IsReading weights safeguard prompt member.output reading
/-- The same, and each turn within the budget is served. Clients' checks and bit checks read the first files; later files on the copies are links. A client's batch lies on the last copies. -/
def ServedWithLinks (view : ServiceView setup.interfaceWithLinks) : Prop :=
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment); let held := besideSetup (first.weights, first.safeguardWeights)
  Opens safeguard weights hash commitments ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧
  ∀ index places file packages, view.withoutLinks.batches[index]? = some (places, file, packages) → ∃ evidence reports,
    (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (file.1, evidence, reports)) ∧
    (∀ slot < setup.schedules.slots, (readings hash commitments (places, held file.1) evidence slot).isSome) ∧
    ∀ member slot own, (member, slot, own) ∈ packages → if setup.WellFormed (0 :: member.prompt) member.output then
      ∃ client ∈ own, provider.Proved safeguard weights hash commitments member (places, held { file.1 with client }) fun shared evidence' => shared = (places, held file.1) ∧ evidence' = evidence
    else own = none

/-! ## What the simulators are given, beside the places of each batch -/

def scores {Mode} (batch : VerifiableInference.Batch Mode) : List (Option ℕ) := batch.corrupted.map (provider.score weights)
omit provider in
/-- The numbers of the corrupted requests in the batch. -/
def numbers {Mode} (batch : VerifiableInference.Batch Mode) : List ℕ := (batch.members.zipIdx.filter (·.1.2)).map (·.2)
def shownVerdicts (places : setup.Places) (members : List (ClientRequest × Bool)) : List ℕ :=
  let texts := members.map fun member => ((provider.score weights member.1).getD 0 :: member.1.prompt, member.1.output)
  (List.range setup.schedules.slots).map fun slot => setup.shownAt slot (setup.wholeVerdict places weights safeguard texts slot)
def clientLeak (batch : VerifiableInference.Batch setup.Places) : PMF ((List (Option ℕ) × List ℕ) × Unit) := PMF.pure ((provider.scores weights batch, numbers batch), ())
/-- A step: also the revealed bits of all slots, of which bitsLeak tells those of own and of asked slots. -/
def leakWithBits (batch : VerifiableInference.Batch setup.Places) : PMF ((List (Option ℕ) × List ℕ) × List ℕ) :=
  PMF.pure ((provider.scores weights batch, numbers batch), provider.shownVerdicts safeguard weights batch.mode batch.members)
/-- A renewal tells nothing but that it happens. A step, as leakWithBits. -/
def leakWithLinks (batch : VerifiableInference.Batch (Option setup.Places)) : PMF ((List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) := PMF.pure <| match batch.mode with
  | some places => let scores := provider.scores weights batch
    ((scores, some (scores.map (·.isSome), numbers batch)), some (provider.shownVerdicts safeguard weights places batch.members))
  | none => ((batch.corrupted.map fun _ => none, none), none)
abbrev simulators : provider.compiled.Simulators :=
  ruledSimulators (setup.kernel.scoredSimulators provider.planned provider.tables provider.somePlaces provider.batchLimit (2 ^ 64) (2 ^ 64) _)
def simulatorForClients : ServiceSimulator setup.interface (List (Option ℕ) × List ℕ) Unit := provider.simulators.forClients ()
def simulatorForBits : ServiceSimulator setup.interface (List (Option ℕ) × List ℕ) (List ℕ) := provider.simulators.forBits ()
def simulatorWithLinks : ServiceSimulator setup.interfaceWithLinks (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  ((provider.provers.linkingSimulator provider.renewals fun _ => none).within budget).grading
    { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }
end Provider

/-! ## One request in a proof, as a commit-and-prove argument -/

section
open CommitAndProve
/-- The index is the weights, an instance is a prompt with an output, and there is no witness. -/
def PublicFiles.relation (files : PublicFiles) : IndexedRelation files.Weights (List Token × List Token) Unit Unit where
  rel weights text _ := files.ValidOutput weights text.1 text.2
  pp _ := ()
def PublicFiles.argumentExtractor (files : PublicFiles) {Proof} : Extractor 256 files.Weights (List Token × List Token) Unit Commitment Proof := ⟨files.extractor, fun _ _ _ _ _ => ()⟩
variable {setup : Setup} (provider : Provider setup)
/-- The argument whose verifier takes the provider's places alone, and no links. -/
def Provider.argumentAtPlaces (safeguard : setup.Safeguard) : Argument 256 setup.Weights (List Token × List Token) Unit Commitment (setup.Weights × setup.kernel.Both provider.planned × Salts) ProofFiles :=
  (Single.system setup.kernel provider.planned provider.tables safeguard provider.somePlaces).asArgument
def Provider.simulatorAtPlaces : Simulator 256 Unit Commitment (List Token × List Token) ProofFiles :=
  Single.simulator setup.kernel provider.planned provider.tables provider.somePlaces provider.somePlaces
/-- **The argument.** Its verifier is that of statement 1, which takes any places and links. Its prover works at the provider's places and brings no link. -/
def Provider.argument (safeguard : setup.Safeguard) : Argument 256 setup.Weights (List Token × List Token) Unit Commitment (setup.Weights × setup.kernel.Both provider.planned × Salts) setup.Proof where
  C := (provider.argumentAtPlaces safeguard).C
  P key text witness := ((provider.argumentAtPlaces safeguard).P key text witness).bind fun files => .pure (provider.somePlaces, files, none, none)
  V commitment text proof := (setup.verify commitment text.1 text.2 proof).asExperimentStep.toCommitAndProve
end
end
end KL.Final
