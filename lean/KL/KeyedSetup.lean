-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSetup.lean: the single theorem for one setup. Any planner makes the files. The indexer's check is a proposition, not a program; it follows when klv and klq accept, and the converse isn't stated. -/
import KL.KeyedCore
import KL.KeyedTight
import KL.KeyedServes
import KL.KeyedHides
import KL.KeyedRuns
import KL.KeyedSlotHand
import KL.FinalKeptAs
import KL.FinalSpec
noncomputable section
namespace KL.Keyed.OneSetup
open KL.Klv KL.Main KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Claims Named Relation Scheme)
open scoped ENNReal Classical
variable [Lifetime]

/-! ## Inputs and public parameters -/

/-- The computation: model spec and safeguards spec (KL/DslSyntax). -/
abbrev Spec : Type := Dsl.Files
/-- The text of the protocol parameters, N and the most links. The text's words proofs and linked aren't tied to these two. -/
structure Par where
  text : String
  (requests links : ℕ)
/-- Texts with their digest, the statement that they are to prove, and the tokenizer's file. The planner picks the pin too, so it checks nothing here. -/
structure Pinned where
  pin : ByteArray
  texts : Sources
  (statement tokens : String)
/-- Spec and parameters as read, with the first key whose text the statement is: what klv keep checks. -/
def Pinned.inputs (pinned : Pinned) (spec : Spec) (par : Par) : Option Dsl.Inputs := Dsl.tiedKey pinned.pin pinned.texts pinned.statement spec par.text
/-- The texts are read as these files under the statement, which is tied to spec and parameters. -/
structure Pinned.States (pinned : Pinned) (files : PublicFiles) (spec : Spec) (par : Par) : Prop where
  read : files.Read pinned.pin pinned.texts (some pinned.statement) pinned.tokens
  tied : (pinned.inputs spec par).isSome
/-- What a planner makes: pinned texts, the files that they are read as, and plans for the prover. -/
structure Planned extends Pinned where
  files : PublicFiles
  plans : Scrolls
/-- **Any function** that is fixed before the hash function. Its own hashing isn't counted, and it picks all that spec and par leave open, such as the key of the parameters and the side files. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
/-- **The indexer's check**: that of the verifier's files against spec and parameters, that of the prover's plans, and a budget that the plans can serve. It doesn't ask that weights exist, or for the check that all tensors in the format can be committed (pairOnto). -/
structure Passes : Prop extends pp.States pp.files pp.spec pp.par where
  accepted : pp.files.Accepted
  planned : pp.files.Planned pp.plans
  requests : 1 ≤ pp.par.requests ∧ pp.par.requests ≤ pp.plans.serves pp.files.schedules.pair ∧ pp.par.requests ≤ Lifetime.turns
  links : honestLinks pp.files.schedules pp.plans ∧ pp.par.links * Scrolls.reads pp.files.schedules.pair ≤ pp.plans.spare pp.files.schedules.pair ∧ pp.par.links ≤ 2 ^ 15
/-- A key names places and a class. -/
abbrev Key : Type := pp.files.Places × Fin 42
def key (name : pp.Key) : pp.files.Places × ℕ := (name.1, name.2)
/-- **The relation**, by the functions of the files. Top.overTheSpec says what it is in the terms of the spec. -/
def relation : Relation pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  Keyed.relation pp.key (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) pp.files.Admitted

/-! ## The provider and the simulator -/

abbrev planned : PairPlans := pp.plans.plans pp.files.schedules.pair
abbrev trees : ℕ := max pp.files.kernel.forest pp.files.kernel.atLink.forest
abbrev provers (first : pp.files.Places) (tables : pp.files.kernel.Witnesses) := pp.files.kernel.dressed pp.planned tables first pp.trees
abbrev renewals (first : pp.files.Places) (tables : pp.files.kernel.Witnesses) := pp.files.kernel.later pp.planned tables (pp.plans.links pp.files.schedules.pair) first pp.trees
/-- The commitment and the one-time file of one secret. -/
def release {Secret : Type} (part : Committed pp.files.protocols.Name Secret) (prover : part.Prover) : DeterministicOracleAlgorithm (Commitment × Bytes) := do
  let made ← part.release (← drawString pp.files.protocols.randomString) prover
  pure (made.commitment, made.weightsFile)
/-- The model's committer of KL.Spun.workers, laid out and salted. It reads no safeguard. -/
def modelProver (tables : Witness pp.files.kernel.model) (weights : pp.files.Weights) (drawn : pp.files.kernel.Both pp.planned × Salts) : pp.files.protocols.model.Prover :=
  let M := pp.files.kernel.model
  (Iop.Scheme.Prover.dress (scheme := M.scheme) ⟨weights, M.tailOf _ drawn.1.1 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ drawn.1.1 1) weights.1),
    fun _ => M.attemptOnce _ tables false weights drawn.1.1⟩ M.schemeLayout).salted drawn.2
end PublicParameters
variable {pp : PublicParameters}
abbrev PublicParameters.Passes.setup (passes : pp.Passes) : Setup := ⟨pp.files, passes.accepted, Final.Proof.listed _ passes.read.listed.1⟩
/-- Places at which the one-time files are made. Any will do (provider_isTheService). -/
def PublicParameters.Passes.first (passes : pp.Passes) : pp.files.Places := (Final.Proof.facts passes.setup).2.1.some
/-- **A rule** fills the prover's tables and meets the plans' rules at all pairs of secrets: a routine for each pair, whose tables for the model's one-time proof follow the weights alone. -/
structure Rule (passes : pp.Passes) where
  model : pp.files.Weights → Witness pp.files.kernel.model
  routine : ∀ weights safeguard, Final.Routine passes.setup pp.plans safeguard weights
  weightsAlone : ∀ weights safeguard, (routine weights safeguard).tables.model = model weights
/-- **The provider**: the service of Provider.renewingBy ahead of its budget (provider_isTheService). -/
def Rule.provider {passes : pp.Passes} (rule : Rule passes) : Keyed.Provider pp.files.Places pp.files.Weights pp.files.Safeguard pp.files.protocols.model.Randomness pp.files.safeguardPart.Randomness :=
  let tables weights safeguard := (rule.routine weights safeguard).tables
  let model weights := pp.modelProver (rule.model weights) weights
  let guard weights safeguard drawn : pp.files.safeguardPart.Prover := ((pp.provers passes.first (tables weights safeguard)).committers passes.first (weights, safeguard) drawn).safeguard _ rfl
  { service weights safeguard := (pp.provers passes.first (tables weights safeguard)).linkingService (pp.renewals passes.first (tables weights safeguard)) (weights, safeguard)
    Randomness := pp.files.kernel.Both pp.planned × Salts
    sample := withSalts (CodeToy.uniform _) pp.trees (2 ^ 35) 32
    releaseModel weights drawn := pp.release _ (model weights drawn)
    releaseSafeguard weights safeguard drawn := pp.release _ (guard weights safeguard drawn)
    begin _ _ drawn := (none, drawn, [])
    modelCoins weights drawn := (model weights drawn).randomness
    safeguardCoins weights safeguard drawn := (guard weights safeguard drawn).randomness }
/-- For files without weights, where nothing is to be hidden. -/
def idle {Mode : Type} : LinkingSimulator (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  ⟨⟨Unit, fun _ => pure (default, [], ()), fun _ _ => pure (default, ()), fun _ _ _ _ => pure ((CodeToy.Argument.noFiles, default), default, ()), fun _ _ _ _ => pure (none, ())⟩, fun _ _ => pure ([], ())⟩
/-- **The service's simulator**, named by the public parameters alone: that of statement 5 for the stand-in on these plans, which opens the first slot alone. -/
def PublicParameters.Passes.inner (passes : pp.Passes) : LinkingSimulator (face pp.files.Places) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  if served : ∃ provider : Final.Provider passes.setup, provider.plans = pp.plans then
    let standIn := passes.setup.standIn pp.plans served; standIn.provers.firstSlotsSimulator standIn.renewals (fun _ => none) 1
  else idle
def Rule.named {passes : pp.Passes} (rule : Rule passes) : Named 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  let modes := pp.files.protocols; let part := pp.files.safeguardPart; let Fits (_ : pp.files.Places) := pp.files.WellFormed
  ⟨argument modes part Fits rule.provider pp.key, linking modes part Fits rule.provider pp.key,
    extractor modes part Fits rule.provider pp.key pp.files.extractor pp.files.safeguardExtractor, simulator modes part Fits rule.provider pp.key passes.inner Lifetime.turns⟩

/-! ## The scheme -/

abbrev Rules : Type := ∀ (pp : PublicParameters) (passes : pp.Passes), Rule passes
variable (planner : Planner) (rules : Rules)
/-- Keys only if the check passes. -/
def named (pp : PublicParameters) : Named 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit := .ifPasses pp.Passes fun passes => (rules pp passes).named
/-- What is to be proved. It names neither planner nor rule. The secrets are vectors in the formats of the planner's files. -/
def claims : Claims where
  Spec := Spec
  Par := Par
  PublicParameters := PublicParameters
  Key := PublicParameters.Key
  Model pp := pp.files.Weights
  Safeguards pp := pp.files.Safeguard
  Request _ := Request
  Shown _ := Unit
  relation := PublicParameters.relation
def scheme : Scheme.WithLinks 256 claims where
  derive spec par := ⟨planner spec par, spec, par⟩
  argument pp := (named rules pp).argument
  linking pp := (named rules pp).linking
  requests := Par.requests
  links := Par.links
  turns _ := Lifetime.turns

namespace Proof
open Final.Proof CommitAndProve.Preprocessing
section
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {key : Key → Mode × ℕ} {inner count}
theorem anyProvider (one other : Keyed.Provider Mode Weights Safeguard _ _) : let S := simulator modes part Fits one key inner count; let S' := simulator modes part Fits other key inner count
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem keys (provider) : (argument modes part Fits provider key).GivesKeys := fun _ => (CommitAndProve.prob_pure ..).trans (if_neg nofun)
end
theorem idle {files : PublicFiles} (places : files.Places) : files.Admitted places [] := by
  obtain ⟨_, _, _ | _⟩ := files <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed Bridge.roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
theorem headed {files : PublicFiles} {reply} (fit : files.WellFormed [] reply) : False := absurd fit.2.2.1 (by simp [Ends.request])
theorem anyClass {files : PublicFiles} {c words reply} (fit : files.WellFormed (c :: words) reply) {d} (lt : d < 42) : files.WellFormed (d :: words) reply := ⟨lt, fit.2⟩
theorem ownReply (setup : Setup) (w : setup.Weights) {c words reply} (fit : setup.WellFormed (c :: words) reply) : ∃ token, ∀ d < 42, setup.ValidOutput w (d :: words) [token] := by
  obtain ⟨-, P, is, -⟩ := validOutput_atClassTwenty setup w words reply (anyClass fit (by decide))
  have z := (Final.Proof.facts setup).2.2.2
  have v : P.ends.vocabulary = setup.schedules.terms.vocabulary := congrArg (·.vocabulary) (z.2.2 P (List.mem_of_getElem? is))
  have small : P.sampled w.tensors words < setup.schedules.terms.vocabulary := by
    rw [Ends.Player.sampled, Final.Proof.oneRace w is, ← v]; exact (Ends.first_spec ..).1 (v ▸ Nat.zero_lt_two.trans_le z.2.1.1)
  refine ⟨P.sampled w.tensors words, fun d lt => (Final.Proof.files setup).own w.plain setup.listed.2.2.2 z (?_ : setup.WellFormed ..) fun i hi => ?_⟩
  · obtain ⟨-, a, b, c, d, e, ⟨f, g⟩, h, k⟩ := fit
    simp only [Ends.request, Ends.Request.length, Ends.Request.token, List.length_cons, List.length_append, List.drop_succ_cons, List.length_drop, List.mem_append] at b c e f g h k
    refine ⟨lt, a, b, ?_, d, ?_, ⟨fun s m => (f s m).symm ▸ ?_, fun n m => le_trans ?_ (g n m)⟩, le_trans ?_ h, fun m => le_trans ?_ (k m)⟩
    all_goals simp only [Ends.request, Ends.Request.length, Ends.Request.token, List.length_cons, List.length_append, List.drop_succ_cons, List.length_drop, List.mem_append, List.length_nil]
    · omega
    · rintro x (m | m); exacts [e x (.inl m), List.mem_singleton.1 m ▸ small]
    · rw [List.getD_append, List.getD_append] <;> simp <;> omega
    all_goals omega
  · obtain rfl : i = 0 := by simpa using hi
    exact (congrArg (Option.map _) is).trans (by simp; rfl)
/-- A right request with bits at each class, and a wrong one without bits at class 0. -/
theorem both (setup : Setup) (w : setup.Weights) (s : setup.Safeguard) (wrong : ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.ValidOutput w text.1 text.2) :
    (∀ c < 42, ∃ words reply bits, setup.ValidOutput w (c :: words) reply ∧ setup.IsVerdict w s (c :: words) reply bits) ∧ ∃ words reply, setup.WellFormed (0 :: words) reply ∧ ¬setup.ValidOutput w (0 :: words) reply := by
  obtain ⟨⟨_ | ⟨c, words⟩, reply⟩, fit, wrong⟩ := wrong; · exact (headed fit).elim
  obtain ⟨token, own⟩ := ownReply setup w fit
  exact ⟨fun d lt => let ⟨v, k, _⟩ := Final.Proof.oneVerdict setup w s (own d lt).1; ⟨_, _, v, own d lt, k⟩, words, reply, anyClass fit (by decide), fun valid =>
    wrong ((Final.Proof.files setup).own w.plain setup.listed.2.2.2 (Final.Proof.facts setup).2.2.2 fit ((validOutput_atExactClass setup w 0 rfl ..).1 valid))⟩
section
open Bridge
omit [Lifetime]
theorem oneHonest (T L B) : (honestyAt T L B).length ≤ 1 := by
  rw [honestyAt, List.length_map, List.length_zip]; refine (min_le_left ..).trans ?_
  unfold Bridge.Setup.models Ends.Lineup.models Ends.Lineup.pick; cases L.lineup <;> simp
theorem counted {X : Bridge.Files} {P Z n bare why} (h : Even.need (plansForm X P Z n bare) why = []) : X.once.rules.length = n := (of_decide_eq_true (Even.need_nil.1 h)).1
theorem backs {T L B X Q P once batch} (h : backAt T L B X Q P once batch = []) : X.once.rules.length ≤ 1 := by
  simp only [backAt, List.append_eq_nil_iff] at h; obtain ⟨-, h⟩ | ⟨-, h⟩ := Door.spares_nil.1 h.1.1.2; · exact h.2
  split at h <;> simp only [totalFaults, lateTotalFaults, List.append_eq_nil_iff] at h
  · exact (counted h.1.1).trans_le ((List.length_map _).trans_le (oneHonest ..))
  · exact (counted h.1).le
theorem backs' {F : Says.Further} {T L B X P once batch Q} (h : F.backAt T L P once batch B X Q = []) : X.once.rules.length ≤ 1 := by
  simp only [Says.Further.backAt, List.append_eq_nil_iff] at h; obtain ⟨-, h⟩ | ⟨-, h⟩ := Door.spares_nil.1 h.1.1.2; · exact h.2
  split at h; split at h; on_goal 2 => split at h
  all_goals simp only [totalFaults, lateTotalFaults, List.append_eq_nil_iff] at h
  iterate 2 exact (counted h.2.1).le
  · exact (counted h.2.1.1).trans_le (((List.length_map _).trans List.length_zipIdx).trans_le (oneHonest ..))
  · exact (counted h.2.1).le
/-- Each line-up has one function, and the plans' check counts the branches by them. -/
theorem oneBranch {files : PublicFiles} {plans} (ok : files.Planned plans) : files.kernel.model.batch.rules.length ≤ 1 := by
  refine (List.length_map _).trans_le ?_
  obtain ⟨⟨T, proofs, L, once, batch⟩, F, shared⟩ := files
  rcases F with _ | ⟨F, a⟩ <;> cases shared <;> replace ok := (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1
  · exact (backs ok :)
  · exact (backs ok :)
  · exact (backs' (List.append_eq_nil_iff.1 ok).1 :)
  replace ok := (List.append_eq_nil_iff.1 ok).1; unfold Says.Further.backBy at ok; dsimp only at ok; split at ok <;> exact (backs' ok :)
end
variable {pp : PublicParameters} {passes : pp.Passes} (rule : Rule passes)
abbrev budget (pp : PublicParameters) : LinkBudget := ⟨pp.par.links, pp.par.requests⟩
theorem renews {P : Final.Provider passes.setup} (same : P.plans = pp.plans) : P.Renews (budget pp) := by
  unfold Final.Provider.Renews; rw [same]; exact ⟨passes.links.1, passes.links.2.1, passes.links.2.2, passes.requests.2.1⟩
theorem served (passes : pp.Passes) (weights : pp.files.Weights) : ∃ P : Final.Provider passes.setup, P.plans = pp.plans :=
  ((provides passes.setup _ passes.planned).2.2 weights fun _ => []).imp fun _ => And.left
theorem isService (other : Final.Provider passes.setup) (same : other.plans = pp.plans) (weights safeguard budget) :
    (rule.provider.service weights safeguard).within budget = other.renewingBy (same ▸ rule.routine weights safeguard) budget := by
  obtain ⟨⟨pinned, files, plans⟩, spec, par⟩ := pp
  cases other; cases same
  exact congrArg (LinkingService.within · budget) (Spun.anyFirst ..)
theorem opened {p} [Big p] {S : Spun p} {H W x h c c'} (first : S.Mode) (k : S.Opens H W x h c c') : let modes := Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun
    (∃ r, c = (modes.model.commit modes.randomString x.1 r).evaluate h) ∧ ∃ r, c' = ((modes.safeguard.get rfl).commit modes.randomString x.2 r).evaluate h :=
  let ⟨⟨r, a⟩, b⟩ := k; let ⟨t, b⟩ := b first; ⟨⟨((S.staff H W).randomness r, ((S.lots H).salts r).1), a first⟩, (t.1, t.2.1), b⟩
theorem onCopies {p} [Big p] {S : Spun p} {H W L first trees x} : OnCopies (S.dressed H W first trees) (S.later H W L first trees) x :=
  ⟨fun _ _ _ _ _ _ => ⟨Spun.on_files rfl rfl rfl, fun _ _ => Spun.on_files rfl rfl rfl⟩, rfl, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
theorem firstOf {n : ℕ} (some : 0 < n) (f : ℕ → ℕ) : ((List.range n).map f).take 1 = [f 0] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some.ne'; simp [List.range_succ_eq_map]
theorem someSlot {files : PublicFiles} {places member} (ok : files.Admitted places [member]) : 0 < files.schedules.slots := by obtain ⟨_, _, _ | _⟩ := files <;> exact ok.1
theorem told (w s name request) (right : pp.relation.holds name w s request) (ok : pp.relation.takes name request) : ∃ reports,
    pp.files.kernel.tells (rule.routine w s).tables (w, s) ⟨(pp.key name).1, [(alone (pp.key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits] := by
  obtain ⟨P, -⟩ := served passes w
  refine ⟨_, congrArg PMF.pure (Prod.ext (Prod.ext (congrArg ([·]) (decide_eq_true ((relation_iff passes.setup w ..).2 right.1))) rfl) (congrArg (List.map · _) (funext fun _ => (rule.routine w s).verdicts ..))), fun bits asked => ?_⟩
  exact (firstOf (someSlot ok) _).trans (congrArg ([·]) ((oneVerdict passes.setup w s right.1.1).unique ((shownRight P w s _ _ ok 0 (someSlot ok)).2 right.1) (right.2 bits asked)))
end Proof
/-- The indexer gives keys just if the check passes. -/
theorem givesKeys_iff (pp) : ((scheme planner rules).argument pp).GivesKeys ↔ pp.Passes := Named.ifPasses_givesKeys fun _ => Proof.keys _
omit planner rules
theorem rulesExist : Nonempty Rules := ⟨fun pp passes => Classical.choice <| by
  by_cases some : Nonempty pp.files.Weights; swap; · exact ⟨⟨fun w => (some ⟨w⟩).elim, fun w => (some ⟨w⟩).elim, fun w => (some ⟨w⟩).elim⟩⟩
  obtain ⟨P, same⟩ := Proof.served passes some.some
  exact ⟨⟨fun _ => P.tables.model, fun w s => ⟨P.tables, same ▸ (P.routine s w).meets, (P.routine s w).verdicts⟩, fun _ _ => rfl⟩⟩⟩
/-- Within its budget the provider's service is that of statements 4 and 5 ahead of its scoring, for any provider on these plans. -/
theorem provider_isTheService {pp : PublicParameters} {passes : pp.Passes} (rule : Rule passes) (other : Final.Provider passes.setup) (same : other.plans = pp.plans) (weights safeguard budget) :
    (rule.provider.service weights safeguard).within budget = other.renewingBy (same ▸ rule.routine weights safeguard) budget := Proof.isService rule other same weights safeguard budget
/-- One simulator serves all rules. -/
theorem oneSimulator {pp : PublicParameters} {passes : pp.Passes} (rule other : Rule passes) : let S := rule.named.simulator; let S' := other.named.simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := Proof.anyProvider rule.provider other.provider
/-- A routine at its own pair of secrets is some rule's. -/
theorem routine_isSomeRule {pp : PublicParameters} (passes : pp.Passes) {weights safeguard} (routine : Final.Routine passes.setup pp.plans safeguard weights) :
    ∃ rule : Rule passes, rule.routine weights safeguard = routine := by
  obtain ⟨other, same⟩ := Proof.served passes weights
  let model := routine.tables.model; let W := other.tables
  have k (w s) : pp.files.kernel.MeetsAt pp.planned pp.files.Admitted W (w, s) := by unfold PublicParameters.planned; rw [← same]; exact (other.routine s w).meets
  have zero {V : pp.files.kernel.Witnesses} {s} (k : pp.files.kernel.Owes pp.planned V (weights, s)) : V.model.branch weights = 0 := Nat.lt_one_iff.1 (k.1.1.trans_le (Proof.oneBranch passes.planned))
  have branch := (zero routine.meets.1).trans (zero (k weights safeguard).1).symm
  have mixed (s) : pp.files.kernel.MeetsAt pp.planned pp.files.Admitted { W with model } (weights, s) := ⟨⟨routine.meets.1.1, (k weights s).1.2⟩, fun string m l y =>
    (congrFun₂ (Guarded.same _ (W := W.at string (weights, s)) (W' := Spun.Witnesses.at { W with model } string (weights, s)) (x := W.load string (weights, s)) branch rfl rfl).1 m l).mpr ((k weights s).2 string m l y)⟩
  refine ⟨⟨fun w => if w = weights then model else W.model, fun w s => if e : w = weights then if e' : s = safeguard then e ▸ e' ▸ routine else ⟨{ W with model }, e ▸ mixed s, (other.verdicts · w s)⟩
    else ⟨W, k w s, (other.verdicts · w s)⟩, fun w s => ?_⟩, by simp⟩
  by_cases e : w = weights; swap; · simp only [e, dite_false, if_false]
  subst e; by_cases e' : s = safeguard; · subst e'; simp [model]
  simp only [e', dite_true, dite_false, if_true]
/-- With weights, some places take every well-formed request, at all classes. -/
theorem somePlaces_takeAll {pp : PublicParameters} (passes : pp.Passes) (some : Nonempty pp.files.Weights) :
    ∃ places, ∀ (scoreClass : Fin 42) (request : Request), pp.files.WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (places, scoreClass) request :=
  let ⟨P, _⟩ := Proof.served passes some.some; ⟨P.somePlaces, fun _ _ => P.takesAnyOne _ _⟩
/-- **Not empty**, given that klv keep with a spec and klq accept, if there are weights. -/
theorem passes_behindTheCheckers {pin texts statement tokens certificates oneTimeNames batchNames build kept plans veil report inputs} (spec : Spec) (parameters : String)
    (tied : Dsl.tiedKey pin texts statement spec parameters = some inputs) (keeps : Entry.keep pin texts certificates oneTimeNames batchNames (some statement) tokens build = some kept)
    (runs : Klp.checks certificates oneTimeNames batchNames plans veil (some statement) tokens pin texts = some report) (yes : report.yes) :
    ∃ setup : Setup, setup.KeptAs build kept ∧ setup.Beside certificates oneTimeNames batchNames ∧ (Nonempty setup.Weights → 2 ^ 13 ≤ report.serves ∧ 1 ≤ report.links ∧ Nonempty setup.Safeguard ∧ ∃ places : setup.Places, ∀ requests links,
      let pp : PublicParameters := ⟨⟨⟨pin, texts, statement, tokens⟩, setup, plans⟩, spec, parameters, requests, links⟩
      (1 ≤ requests → requests ≤ min report.serves Lifetime.turns → links ≤ min report.links (2 ^ 15) → pp.Passes) ∧
      (∀ (scoreClass : Fin 42) (request : Request), setup.WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (places, scoreClass) request) ∧ ∀ weights safeguard,
        (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (places, scoreClass) weights safeguard request ∧ pp.relation.takes (places, scoreClass) request) ∧
        ∃ request : Request, request.bits = none ∧ setup.WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (places, 0) weights safeguard request) := by
  obtain ⟨setup, read, ⟨rfl, rfl, rfl⟩, kept⟩ := keep_givesSetup keeps
  obtain ⟨⟨ok, -, texts⟩, providers, -⟩ := plansChecker_givesProvider setup read runs yes
  refine ⟨setup, kept, ⟨rfl, rfl, rfl⟩, fun ⟨w⟩ => ?_⟩
  obtain ⟨P, rfl, -, limit, once, renews⟩ := providers w fun _ => []
  refine ⟨((provider_served P).2.2.trans_eq limit).trans (min_le_left ..), once, ⟨P.tables.blank⟩, P.somePlaces, fun requests links => ⟨fun a b c => ?_, fun _ _ => P.takesAnyOne _ _, fun w s => ?_⟩⟩
  · have k := renews ⟨links, requests⟩ c (le_min_iff.1 b).1
    exact ⟨⟨read, Option.isSome_of_eq_some tied⟩, setup.accepted, ok, ⟨a, k.2.2.2, (le_min_iff.1 b).2⟩, k.1, k.2.1, k.2.2.1⟩
  obtain ⟨right, words, reply, fit, wrong⟩ := Proof.both setup w s (texts w).2
  exact ⟨fun c => let ⟨p, o, v, valid, is⟩ := right c c.2; ⟨⟨p, o, some v⟩, rfl, ⟨valid, by rintro _ ⟨⟩; exact is⟩, P.takesAnyOne _ _ valid.1⟩, ⟨words, reply, none⟩, rfl, fit, fun k => wrong k.1⟩
/-- The files that are read under a statement meet 13, 13 for a class, or 14 with the settings that text, tokens and files give. -/
theorem statedByText (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) :
    (∃ stock checked, type_of% (overTheStatement setup stock text checked)) ∨ (∃ stock checked, type_of% (overTheStatementOfAClass setup stock text checked)) ∨
    ∃ further, type_of% (overTheFurtherStatement setup (Says.Further.ofText setup.schedules setup.layout text tokens) text further) := by
  have k := read.stated
  split_ifs at k with y
  · exact ((of_decide_eq_true y).2.imp (fun c => ⟨k, c, overTheStatement setup k text c⟩) fun c => ⟨k, c, overTheStatementOfAClass setup k text c⟩).imp_right .inl
  obtain ⟨⟨settings, said⟩, further⟩ := Option.ne_none_iff_exists'.1 k.1
  obtain ⟨m, a, -⟩ := Entry.further_some (k.2.symm.trans further)
  obtain rfl : text = said := Option.some.inj m
  dsimp only at a; subst a
  exact .inr (.inr ⟨further, overTheFurtherStatement setup _ _ further⟩)
/-- **At a class that allows no gap**, each token of a right reply is the one that the function draws. -/
theorem right_atExactClass {pp : PublicParameters} (passes : pp.Passes) (key : pp.Key) (exact : key.2.1 % 7 = 0) (weights safeguard request) (right : pp.relation.holds key weights safeguard request) :
    ∀ position (within : position < request.reply.length), pp.files.nextToken weights (request.words ++ request.reply.take position) = some request.reply[position] :=
  (validOutput_atExactClass passes.setup weights key.2 exact request.words request.reply).1 right.1
end KL.Keyed.OneSetup
