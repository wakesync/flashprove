-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedWraps.lean: zero knowledge after given answers, from the service up to the arguments with indexer and commit keys. After KL/KeyedHides, PathsSchemeWrap, PathsSchemeLate and OnceKeys. -/
import KL.PickedAt
import KL.OnceSchemeSecure
import KL.PathsSchemeSetup
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing.Picked
open VerifiableInference.Given FlashProve FlashProve.Compiler
variable {K K' M G Rq Sh : Type} {B : Argument 256 K M G Rq} {R : Relation K M G Rq Sh} {budget : Budget K Rq} {l : Trace 256} {S : Simulator B Sh} {ζ : ℕ → ℝ≥0∞}
theorem HidesAt.lazily {B' : Argument 256 K' M G Rq} {X : Lazily B B'} {R' budget'} (C : X.Carries R R' budget budget') {S'} (T : X.Simulates R' S S') (h : HidesAt l R B budget S ζ) :
    HidesAt l R' B' budget' S' fun t => ζ (t + X.turns * (X.each + X.first)) := fun m s t V Z fair bound => by
  rw [(Lazily.ideal_eq (V := V) C fair T).1]
  exact Under.map _ (fun f => (Lazily.real_eq (Rel := fun _ _ _ => True) C fair f (fun _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun _ _ _ _ _ _ => id).1)
    (h m s _ (X.watcher V Z) _ (Lazily.asker_fair (V := V) C fair) fun _ => Wrap.ahead_bound ⟨X.few.1, X.few.2 _⟩ _ _ _ _ (bound _))
theorem Under.reads {α β} {a : OracleAlgorithm 256 α} {b : OracleAlgorithm 256 β} {q ε} (F : β → α) (real : ∀ f, endRule.on f = f → a.run f = (b.run f).map F) (k : Under l b q ε) : Under l a (q.map F) (ε + stuckAt l) :=
  Under.ruled (b := b.bind fun o => .pure (F o)) (fun f e => by rw [real f e, run_bind]; rfl) (Under.map F (fun _ => run_bind ..) k)
theorem HidesAt.lifts {B' : Argument 256 K M G Rq} {X : Lifts B B'} (runs : ∀ f, endRule.on f = f → ∃ names keys, X.Runs f names keys) {n} (few : ∀ start, Wrap.Few (X.opening start) n) {S'} (T : X.Simulates S S') (h : HidesAt l R B budget S ζ) :
    HidesAt l R B' budget S' fun t => ζ (t + n) + stuckAt l := fun m s t V Z fair bound => by
  rw [(Lifts.ideal_eq (R := R) (V := V) (Z := Z) (model := m) (guard := s) T).1]
  exact Under.reads _ (fun f e => let ⟨_, _, k⟩ := runs f e; (Lifts.real_eq k).1) (h m s _ (X.watcher V) _ (Lifts.fair_back (X := X) fair) fun _ => Wrap.watch_bound (fun _ => Lifts.down_bound _ _ (bound _)) _ _ (few _))
end CommitAndProve.Preprocessing.Picked
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
variable {l : QueryLog}
section
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
open Proof.Hides in
theorem hiddenAt (starts : Starts provider) {budget : LinkBudget} {turns most} {admits : Weights → Safeguard → Mode → List ClientRequest → Prop} (few : turns ≤ most)
    (takes : ∀ weights safeguard, Takes key Valid Admits (admits weights safeguard) weights) {inner} {tells : Weights → Safeguard → VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ weights safeguard name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells weights safeguard ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ weights safeguard, Hidden l (inner.within budget) ((running provider budget weights safeguard).trimming (Compiler.firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (tells weights safeguard))) (Limits.withLinks ⟨admits weights safeguard, turns, most, most⟩) error) :
    HidesAt l (relation key Valid IsVerdict Admits).withLinks (linking modes part Fits provider key).argument (renewing budget.links budget.batches turns) (simulator modes part Fits provider key inner turns).linked
      fun queries => if queries ≤ most then error else 1 := fun w s t V Z fair bound => by
  dsimp only; split; swap; · exact Under.one
  let run : Run _ (Limits.withLinks ⟨admits w s, turns, most, most⟩) := ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads modes part key).batch = some batch from mem)
      · rfl
      · exact takes w s name request ((fair _ _ chosen).1 request rfl).1 ((fair _ _ chosen).2.1 request rfl),
    fun _ _ => bounded _ Z (fewer Z fair) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few, le_rfl⟩
  have once := (hides w s run).2
  dsimp only at once
  erw [ideal_eq V Z fair (told w s), repeating_experiment _ _ _ _ once]
  exact (hides w s).under run _ (real_eq V Z fair starts)
end
theorem CommitKeys.hidesAt {Key Model Safeguards Request Shown : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {O : CommitKeys L} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget}
    (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
    {S : L.Simulator Shown} {ζ} (below : HidesAt l R L.argument budget S.linked ζ) : HidesAt l R O.linking.argument budget (O.simulator S).linked fun t => ζ (t + (first + 2 * each)) + stuckAt l := by
  refine HidesAt.lifts (X := O.lifts Indexed.Proof.plainly) (fun f e => let ⟨_, k⟩ := steady f; ⟨_, _, CommitKeys.runs e.symm k⟩) (fun start => Indexed.Proof.few_of (Q := Any) ?_) (CommitKeys.simulates S) below
  simp only [CommitKeys.lifts, Indexed.Proof.plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop} {key : Key → Mode × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)}
  {first each turns links N : ℕ} {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {Admits : Mode → List ClientRequest → Prop} {Admits' : M → List ClientRequest → Prop} (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1)
include valid verdict admits
section
variable {X : Sealing (Indexed.paired modes place)} {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {S : (Indexed.directLinks part Fits provider place key).Simulator Unit} {ζ}
  (below : HidesAt l (Once.tagged key Valid' IsVerdict' Admits' place) (Indexed.directLinks part Fits provider place key).argument (renewing links N turns) S.linked ζ)
include below
open Indexed Indexed.Proof in
theorem Indexed.hidesAt (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (pasted X part mode made model safeguard proof) each Any) :
    HidesAt l (relation key Valid IsVerdict Admits).withLinks (Indexed.linking X part Fits provider key index).argument (renewing links N turns) (Indexed.simulator X part Fits provider key index S).linked fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Brief X index (part := part) plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Brief X index (part := part) endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal : idealExp (relation key Valid IsVerdict Admits).withLinks (Indexed.linking X part Fits provider key index).argument (Indexed.simulator X part Fits provider key index S).linked model guard V Z =
      idealExp (relation key Valid IsVerdict Admits).withLinks (linkingBy X part Fits provider key index plainly).argument (Indexed.simulator X part Fits provider key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  exact Under.ruled (fun h e => real_same (Fits := Fits) (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesAt.wraps (X := wraps Fits provider key brief turns) (carries brief valid verdict admits) (simulates brief S) below model guard t V Z fair bound)
open Keyed.Late Keyed.Late.Proof in
theorem Late.hidesAt (tag : Tag) (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any) :
    HidesAt l (relation key Valid IsVerdict Admits).withLinks (Late.linking X part Fits provider key).argument (renewing links N turns) (Late.simulator X part Fits provider key S).linked fun queries => ζ (queries + turns * (each + first)) + stuckAt l := by
  have brief : Brief X (part := part) Indexed.Proof.plainly first each := ⟨fun _ => (Indexed.Proof.plainly_eq _).symm ▸ short.1 _, fun _ _ _ _ _ => (Indexed.Proof.plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have ideal : idealExp (relation key Valid IsVerdict Admits).withLinks (Late.linking X part Fits provider key).argument (Late.simulator X part Fits provider key S).linked model guard V Z =
      idealExp (relation key Valid IsVerdict Admits).withLinks (linkingBy X part Fits provider key Indexed.Proof.plainly).argument (Late.simulator X part Fits provider key S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [ideal]
  exact Under.ruled (fun h e => Late.Proof.real_same (X := X) (Fits := Fits) (provider := provider) (key := key) (rule := Indexed.Proof.plainly) e.symm model guard V Z)
    (HidesAt.lazily (X := lazily Fits provider key tag brief turns) (carries brief valid verdict admits) (simulates brief S) below model guard t V Z fair bound)
end
namespace Once
variable {Y : Outer (Indexed.paired modes place)} {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {n m : ℕ} (once : FewAlg Y.make n Any)
  (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
  {S : (Indexed.directLinks part Fits (serving Y part provider) place key).Simulator Unit} {ζ}
  (hidden : HidesAt l (tagged key Valid' IsVerdict' Admits' place) (Indexed.directLinks part Fits (serving Y part provider) place key).argument (renewing links N turns) S.linked ζ)
include once pastes hidden
theorem aheadAt (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any) : let O := ahead Y part Fits provider key index
    HidesAt l (relation key Valid IsVerdict Admits).withLinks O.linking.argument (renewing links N turns) (O.simulator (Indexed.simulator _ part Fits _ key index S)).linked
      fun q => ζ (q + (n + 2 * (n + m)) + turns * each + first) + stuckAt l + stuckAt l :=
  CommitKeys.hidesAt (O := ahead Y part Fits provider key index) (fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩)
    (FewAlg.bind once (fun x _ => ⟨fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl)
    (Indexed.hidesAt valid verdict admits hidden short)
theorem lateAt (tag : Tag) (short : (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any) : let O := late Y part Fits provider key
    HidesAt l (relation key Valid IsVerdict Admits).withLinks O.linking.argument (renewing links N turns) (O.simulator (Late.simulator _ part Fits _ key S)).linked
      fun q => ζ (q + (n + 2 * (n + m)) + turns * (each + first)) + stuckAt l + stuckAt l :=
  CommitKeys.hidesAt (O := late Y part Fits provider key) (fun _ => ⟨Late.Proof.namesBy (X := Y.inner) (part := part) Fits _ key endRule, rfl⟩)
    (FewAlg.bind once (fun x _ => ⟨fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl)
    (Late.hidesAt valid verdict admits hidden tag short)
end Once
end KL.Keyed
