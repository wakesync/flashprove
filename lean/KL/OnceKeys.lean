-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceKeys.lean: the steps of KL/KeyedNotion.lean with a key for each commitment. The indexer also commits to the indexes of the commit proofs and the checks read their keys. -/
import KL.PathsSchemeWrap
import KL.OnceLift
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open Indexed (reading)
open scoped ENNReal Classical
local notation "Yes" => CommitAndProve.Preprocessing.Passes
local notation "Det" => DeterministicOracleAlgorithm
variable {Key Model Safeguards Request Shown : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A}
variable (L) in
/-- A key for each commitment: the indexer, what the provider adds to a commit proof, and the checks under the keys. -/
structure CommitKeys where
  (ModelKey SafeguardsKey : Type)
  index : Det (ModelKey × SafeguardsKey)
  pasteModel : ModelKey → A.Commitment → A.CommitProof → Det A.CommitProof
  pasteSafeguards : SafeguardsKey → A.Commitment → A.CommitProof → Det A.CommitProof
  checkModel : ModelKey → A.Commitment → A.CommitProof → Check Unit
  checkSafeguards : SafeguardsKey → A.Commitment → A.CommitProof → Check Unit
  checkLink : ModelKey × SafeguardsKey → A.Commitment → A.Commitment → L.Link → L.LinkProof → Check Unit
namespace CommitKeys
variable (O : CommitKeys L)
/-- **The argument.** Commitments, openings, proofs of requests and their checks stay. -/
def argument : Argument 256 Key Model Safeguards Request :=
  { A with
    ModelKey := A.ModelKey × O.ModelKey
    SafeguardsKey := A.SafeguardsKey × O.SafeguardsKey
    index := A.index.bind fun | none => .pure none | some names => (reading endRule O.index).bind fun made => .pure (some (((names.1.1, made.1), names.1.2, made.2), names.2))
    commitModel := fun key model => (A.commitModel key.1 model).bind fun out => (reading endRule (O.pasteModel key.2 out.1 out.2.1)).bind fun proof => .pure (out.1, proof, out.2.2)
    commitSafeguards := fun key st guard => (A.commitSafeguards key.1 st guard).bind fun out => (reading endRule (O.pasteSafeguards key.2 out.1 out.2.1)).bind fun proof => .pure (out.1, proof, out.2.2)
    opensModel := fun key => A.opensModel key.1
    opensSafeguards := fun key => A.opensSafeguards key.1
    verifyModel := fun key c proof => decides (O.checkModel key.2 c proof)
    verifySafeguards := fun key c proof => decides (O.checkSafeguards key.2 c proof) }
/-- **Links** are made as before and checked under the commit keys. -/
def linking : Linking O.argument :=
  { L with renew := fun keys => L.renew (keys.1.1, keys.2.1), verifyLink := fun keys c c' link proof => decides (O.checkLink (keys.1.2, keys.2.2) c c' link proof) }
def extractor (E : Extractor A) : Extractor O.argument := ⟨fun key => E.model key.1, fun key => E.safeguards key.1⟩
def keys (names : A.Keys) (made : O.ModelKey × O.SafeguardsKey) : O.argument.Keys := (((names.1.1, made.1), names.1.2, made.2), names.2)
/-- Keys and commit proofs, from those below. -/
def opening (start : A.Keys × A.Published) : Det (O.argument.Keys × O.argument.Published) := do
  let made ← O.index
  let (c, π) := start.2.1; let (c', π') := start.2.2
  pure (O.keys start.1 made, (c, ← O.pasteModel made.1 c π), c', ← O.pasteSafeguards made.2 c' π')
open Wrap (on) in
/-- **The simulator** runs indexer and pasting on the answers of the one below. -/
def simulator (S : L.Simulator Shown) : O.linking.Simulator Shown :=
  { S with start := S.start.bind fun started => started.elim (.pure none) fun a => (on S.answer (O.opening a.1) a.2).map fun r => some (r.1, r.2.2) }
def named (E : Extractor A) (S : L.Simulator Shown) : Named 256 Key Model Safeguards Request Shown := ⟨O.argument, O.linking, O.extractor E, O.simulator S⟩

/-! ## Proofs -/

open Indexed.Proof Keyed.Proof.Sound
def lifts (rule : HashRule) : Lifts L.argument O.linking.argument where
  opening start := ((O.opening (CommitAndProve.Preprocessing.Proof.downKeys L start.1, start.2)).underRule rule).bind fun r => .done (r.1.withCommitKeys, r.2)
  proof := id
  state := id
variable {O} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget} {f : Hash} {names : A.Keys}
theorem opening_eq (rule start) : ((O.lifts rule).opening start).evaluate f = let h := rule.on f; let made := O.index.evaluate h
    ((O.keys (CommitAndProve.Preprocessing.Proof.downKeys L start.1) made).withCommitKeys, (start.2.1.1, (O.pasteModel made.1 start.2.1.1 start.2.1.2).evaluate h), start.2.2.1, (O.pasteSafeguards made.2 start.2.2.1 start.2.2.2).evaluate h) := by
  simp only [lifts, through_evaluate_bind, evaluate_underRule, opening, evaluate_bind, evaluate_pure]; rfl
theorem index_run (named : A.index.run f = .pure (some names)) : O.argument.index.run f = .pure (some (O.keys names (O.index.evaluate (endRule.on f)))) := by
  simp only [argument, CommitAndProve.run_bind, named, PMF.pure_bind, run_reading, OracleAlgorithm.run]; rfl
theorem runs {rule : HashRule} (same : rule.on f = endRule.on f) (named : A.index.run f = .pure (some names)) :
    (O.lifts rule).Runs f names.withCommitKeys (O.keys names (O.index.evaluate (endRule.on f))).withCommitKeys := by
  refine ⟨?_, ?_, fun p => by rw [opening_eq, same]; rfl, fun model guard => ?_, fun s key request => ?_⟩
  · simp only [Linking.argument, CommitAndProve.run_bind, named, PMF.pure_bind]; rfl
  · simp only [Linking.argument, CommitAndProve.run_bind, index_run named, PMF.pure_bind]; rfl
  · simp only [opening_eq, same]
    simp only [Argument.commits, Linking.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading]
    rfl
  · exact Eq.trans (by cases request <;> rfl) (PMF.map_id _).symm
def simulates (S : L.Simulator Shown) : (O.lifts plainly).Simulates S.linked (O.simulator S).linked where
  state := id
  start := by
    have k d s := on_map (answer := S.answer) (answer' := S.linked.answer) (none, ·) (fun _ _ => rfl) (fun r : O.argument.Keys × O.argument.Published => (r.1.withCommitKeys, r.2)) d s
    simp only [Linking.Simulator.linked, simulator, lifts, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, PMF.map_comp]; erw [k, PMF.map_comp]; rfl
  answer _ _ := (PMF.map_id _).symm
  prove _ x shown := Eq.trans (by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> rfl) (PMF.map_id _).symm
theorem givesKeys (named : ∀ f, ∃ names, A.index.run f = .pure (some names)) : O.argument.GivesKeys := fun f => by
  obtain ⟨_, k⟩ := named f; rw [PrCoins, index_run k, CommitAndProve.prob_pure]; exact if_neg nofun
variable (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ}
  (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
include steady short in
theorem zeroKnowledge {S : L.Simulator Shown} {ζ} (below : ZeroKnowledge R L.argument budget S.linked ζ) :
    ZeroKnowledge R O.linking.argument budget (O.simulator S).linked fun t => ζ (t + (first + 2 * each)) + 1 / 2 ^ 250 := by
  refine Lifts.zeroKnowledge (X := O.lifts plainly) (Good := fun h => endRule.on h = h) (fun _ _ => rarely) (fun f e => let ⟨_, k⟩ := steady f; ⟨_, _, runs e.symm k⟩) (fun start => few_of (Q := Any) ?_) (simulates S) below
  simp only [lifts, plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
omit steady short
theorem decides_iff {check : Check Unit} : Yes f (decides check) ↔ Check.at (endRule.on f) check = some () := (passes_iff (run_decides ..)).trans isSome_unit
include steady in
/-- **Completeness**, if at each oracle the provider runs as that of a complete argument whose yeses carry over. -/
theorem completeness {α} (opens : ∀ model guard, CommitAndProve.Pr (openExp L.argument model guard) (fun _ => {some false}) ≤ α)
    (below : ∀ f (names : A.Keys), A.index.run f = .pure (some names) → ∃ (B : Argument 256 Key Model Safeguards (Option Request)) (Y : Lifts B L.argument) (own : B.Keys), Y.Runs f own names.withCommitKeys ∧ Completeness R B budget α ∧ ∀ p,
      let q := ((Y.opening (own, p)).evaluate f).2; let h := endRule.on f; let made := O.index.evaluate h
      Yes f (B.verifyModel own.1.1 p.1.1 p.1.2) → Yes f (B.verifySafeguards own.1.2 p.2.1 p.2.2) →
      (Check.at h (O.checkModel made.1 q.1.1 ((O.pasteModel made.1 q.1.1 q.1.2).evaluate h)) = some () ∧ Check.at h (O.checkSafeguards made.2 q.2.1 ((O.pasteSafeguards made.2 q.2.1 q.2.2).evaluate h)) = some ()) ∧
      ∀ key request π, Yes f (B.verify (own.2 key).2 p.1.1 p.2.1 request π) → Yes f (O.linking.argument.verify ((O.keys names made).withCommitKeys.2 key).2 q.1.1 q.2.1 request (Y.proof π))) :
    Completeness R O.linking.argument budget α := by
  refine ⟨fun model guard => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (opens model guard), fun model guard V Z fair f => ?_⟩
  · obtain ⟨_, k⟩ := steady f
    simp only [openExp, Argument.withKeys, Linking.argument, argument, bind, CommitAndProve.run_bind, k, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, run_reading, Option.map_some]; rfl
  obtain ⟨names : A.Keys, k⟩ := steady f; obtain ⟨B, Y, own, a, complete, passes⟩ := below f names k
  have b := runs (O := O) (rule := endRule) rfl k
  let X : Lifts B O.linking.argument := ⟨fun s => (Y.opening s).bind (O.lifts endRule).opening, Y.proof, Y.state⟩
  have e p : (X.opening (own, p)).evaluate f = ((O.lifts endRule).opening (names.withCommitKeys, ((Y.opening (own, p)).evaluate f).2)).evaluate f := by rw [← a.same p]; exact through_evaluate_bind ..
  refine Lifts.serves (X := X) ⟨a.named, b.keyed, fun p => e p ▸ b.same _, fun m g => ?_, fun s key request => (b.proves ..).trans ((PMF.map_id _).trans (a.proves ..))⟩ complete fair fun p => ?_
  · rw [b.commits, a.commits, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun o => congrArg (·, _) (congrArg Prod.snd (e _).symm))
  · intro q x y; obtain ⟨u, v⟩ := passes p x y
    simp only [q, e, opening_eq]; exact ⟨⟨decides_iff.2 u.1, decides_iff.2 u.2⟩, v⟩
include short in
/-- **A cheat is one below** that runs the indexer first, if the judge reads no new key. -/
theorem cheats (plain : O.index.underRule endRule = O.index) {E : Extractor A} {T : Type} {judge : L.argument.Keys → A.Commitment → A.Commitment → T → OracleAlgorithm 256 Bool} {judge' Wrong ε}
    (same : ∀ (names : A.Keys) made, judge' (O.keys names made).withCommitKeys = judge names.withCommitKeys) (k : CheatsAtMost L.argument (L.extractor E) judge Wrong ε) :
    CheatsAtMost O.linking.argument (O.linking.extractor (O.extractor E)) judge' Wrong fun a b => ε (a + first) b := by
  intro a b St committer prover x y
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (k (a + first) b St
    (fun names => (Wrap.alg O.index).bind fun made => committer (O.keys (CommitAndProve.Preprocessing.Proof.downKeys L names) made).withCommitKeys) prover (fun _ => Wraps.alg_bound (fun _ => Wraps.more _ (x _)) _ _ (few_of short)) y)
  rw [CommitAndProve.Preprocessing.Proof.withKeysAndTrace_linked, CommitAndProve.Preprocessing.Proof.withKeysAndTrace_linked]
  simp only [Argument.withKeysAndTrace, argument, reading, plain, ← alg_eq, Wraps.trace_bind, bind, pure, CommitAndProve.run_bind, PMF.bind_bind]
  refine congrArg _ (funext fun | (none, _) => by simp only [OracleAlgorithm.withTrace, OracleAlgorithm.run, PMF.pure_bind] | (some names, _) => ?_)
  simp only [Wraps.trace_bind, OracleAlgorithm.withTrace, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, List.append_nil, List.append_assoc]
  refine congrArg _ (funext fun made => ?_)
  erw [same names made.1]; rfl
include steady short in
/-- **All four**, from the argument below and from what holds under the new keys. -/
theorem secure (plain : O.index.underRule endRule = O.index) {R : Relation Key Model Safeguards Request Shown} {N links turns} (few : N ≤ turns) {E : Extractor A} {S : L.Simulator Shown} {β ε : ℕ → ℝ≥0∞} {ζ ζ'} :
    let B := L.argument; let B' := O.linking.argument; let E' := O.linking.extractor (O.extractor E)
    Completeness R.withLinks B' (renewing links N turns) 0 → Soundness R.withLinks B' E' (fun a b => ε (a + b)) →
    (CheatsAtMost B' E' (fun keys cm _ (π : B'.CommitProof) => B'.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
      CheatsAtMost B' E' (fun keys _ cm' (π : B'.CommitProof) => B'.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b)) →
    (CheatsAtMost B (L.extractor E) (fun keys cm _ (x : Model × B.ModelCoins) => B.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) (fun a b => β (a + b)) ∧
      CheatsAtMost B (L.extractor E) (fun keys _ cm' (x : Safeguards × B.SafeguardsCoins) => B.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b)) → (∀ q, β (q + first) ≤ ε q) →
    ZeroKnowledge R.withLinks B (renewing links N turns) S.linked ζ → (∀ q ≤ 2 ^ 64, ζ (q + (first + 2 * each)) + 1 / 2 ^ 250 ≤ ζ') →
    (O.named E S).Secure R N links turns 0 (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  intro B B' E' complete sound members opens within hidden small
  have le a b : β (a + first + b) ≤ ε (a + b) := by rw [Nat.add_right_comm]; exact within _
  have u : CheatsAtMost B' E' (fun keys cm _ (x : Model × B'.ModelCoins) => B'.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) fun a b => β (a + first + b) := cheats (ε := fun a b => β (a + b)) short plain (fun _ _ => rfl) opens.1
  have v : CheatsAtMost B' E' (fun keys _ cm' (x : Safeguards × B'.SafeguardsCoins) => B'.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + first + b) := cheats (ε := fun a b => β (a + b)) short plain (fun _ _ => rfl) opens.2
  refine .of_linked few ⟨complete, ⟨members.1, members.2, fun a b St c p x y => (u a b St c p x y).trans (le ..), fun a b St c p x y => (v a b St c p x y).trans (le ..)⟩, sound,
    fun w s t V Z fair few => (zeroKnowledge steady short hidden w s t V Z fair few).imp_left fun near => ?_⟩
  split; · exact near.trans (small _ ‹_›)
  exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
end CommitKeys
end KL.Keyed
