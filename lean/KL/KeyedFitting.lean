-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedFitting.lean: completeness and zero knowledge under keys for all right requests that the service admits at its own secrets. After KL/KeyedServes, KL/PathsSchemeWrap and KL/OnceSchemeSecure. -/
import KL.OnceSchemeSecure
import KL.PathsSchemeSetup
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Fitting
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
section
variable {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → M × ℕ} {Valid : M → Weights → List Token → List Token → Prop} {IsVerdict : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {admits : Weights → Safeguard → M → List ClientRequest → Prop}
variable (key Valid IsVerdict admits) in
def relation : Relation Key Weights Safeguard Request Unit :=
  ⟨fun name w s request => (Keyed.relation key Valid IsVerdict (admits w s)).holds name w s request ∧ admits w s (key name).1 [alone (key name).2 request], fun _ _ => True, fun _ _ _ _ => ()⟩
open Keyed.Proof.Serving in
theorem serves (plain : Plain modes part) (starts : Starts provider) (opens : Opens provider) (first : FirstSlot provider) {budget : LinkBudget} {turns} (some : 1 ≤ budget.batches ∧ turns < 2 ^ 64)
    (empty : ∀ weights safeguard, ∃ mode, admits weights safeguard mode []) (fits : ∀ mode weights prompt output, Valid mode weights prompt output → Fits mode prompt output)
    (one : ∀ mode weights safeguard prompt output a b, Valid mode weights prompt output → IsVerdict mode weights safeguard prompt output a → IsVerdict mode weights safeguard prompt output b → a = b)
    (serves : ∀ weights safeguard, HoldsInEveryRun (running provider budget weights safeguard) (limits (admits weights safeguard) (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash)) :
    Completeness (relation key Valid IsVerdict admits).withLinks (linking modes part Fits provider key).argument (renewing budget.links budget.batches turns) 0 := by
  refine ⟨opening opens, fun weights safeguard V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨any, few⟩ := some
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, hr, e₁, -, e₂, rfl⟩ := committed m₁ m₂
  obtain ⟨⟨c, files, s⟩, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts weights safeguard (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, rfl⟩ := e₃
  rw [← e₄] at e₁; rw [← e₅] at e₂
  have begun : At (provider.service weights safeguard) budget endRule f (limits (admits weights safeguard) (turns + 1)).admits _ [] _ := .start started
  obtain ⟨mode, none'⟩ := empty weights safeguard
  have once := (begun.probe plain.has (serves weights safeguard) few (Nat.zero_le _) (mode := mode) any none').1
  obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨ivk, _, _, _, -, -, -, -, all⟩ := loop (A := (linking modes part Fits provider key).argument) (Z := Z) (f := f)
    (start := ((((), ()), fun name => ((((), ()), key name), ((), ()), key name)), cut _ (c, (files.headD CodeToy.Argument.noFiles).weights),
      cut _ ((files.headD CodeToy.Argument.noFiles).safeguardCommitment, (files.headD CodeToy.Argument.noFiles).safeguardWeights)))
    (Kept modes part Fits provider key budget weights safeguard f (limits (admits weights safeguard) (turns + 1)).admits r c files)
    (fun v st x out _ inv asked made => Kept.step (Admits := admits weights safeguard) plain.has (serves weights safeguard) few any first (fun _ _ _ => id) none' (fits · weights) (one · weights safeguard) inv (fun r y => ((fair v x asked).1 r y).1) (fun r y => ((fair v x asked).1 r y).2) (fair v x asked).2.2 made)
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨_, _, begun, rfl, rfl, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  exact ⟨⟨Proof.Serving.passes (run_decides once.1), Proof.Serving.passes (run_decides once.2)⟩, all⟩
theorem hides (starts : Starts provider) {budget : LinkBudget} {turns most} (few : turns ≤ most) {inner} {tells : Weights → Safeguard → VerifiableInference.Batch M → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ weights safeguard name request, (relation key Valid IsVerdict admits).holds name weights safeguard request → ∃ reports,
      tells weights safeguard ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ weights safeguard, ZeroKnowledgeBy (inner.within budget) ((running provider budget weights safeguard).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (tells weights safeguard))) (Limits.withLinks ⟨admits weights safeguard, turns, most, most⟩) error) :
    ZeroKnowledge (relation key Valid IsVerdict admits).withLinks (linking modes part Fits provider key).argument (renewing budget.links budget.batches turns) (simulator modes part Fits provider key inner turns).linked
      fun queries => if queries ≤ most then error else 1 := by
  intro w s t V Z fair bound
  refine ⟨?_, Keyed.Proof.Hides.consistent (Valid := Valid) (IsVerdict := IsVerdict) (Admits := admits w s) (weights := w) (safeguard := s) V Z⟩
  by_cases le : t ≤ most
  · exact (Keyed.Proof.Hides.near (Valid := Valid) (IsVerdict := IsVerdict) (Admits := admits w s) V Z (fun v x e => ⟨fun r y => ((fair v x e).1 r y).1, fun r y => ((fair v x e).1 r y).2, (fair v x e).2.2⟩) starts (fun _ _ _ => id)
      (fun name request a b => told w s name request ⟨a, b⟩) few le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end
open Keyed.Proof.Sound Indexed.Proof
variable {place : Mode × Tag → M} {key : Key → Mode × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)} {first each turns links N : ℕ}
  {R : Relation (Key × Tag) Weights Safeguard Request Unit} {R' : Relation Key Weights Safeguard Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
include same
section
open KL.Keyed.Indexed hiding completeness zeroKnowledge linking simulator
variable {X : Sealing (paired modes place)} {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness}
theorem carried {rule first each} (brief : Brief X index (part := part) rule first each) : (wraps Fits provider key brief turns).Carries R.withLinks R'.withLinks (renewing links N turns) (renewing links N turns) :=
  ⟨fun _ _ _ _ _ right r m => (congrFun₃ (same ..).1 ..).mpr (right r m), fun _ _ _ taken r m => (congrFun (same ..).2 _).mpr (taken r m), fun _ _ _ _ _ => rfl,
    (carries (Valid := fun _ _ _ _ => True) (IsVerdict := fun _ _ _ _ _ _ => True) (Admits := fun _ _ => True) (Valid' := fun _ _ _ _ => True) (IsVerdict' := fun _ _ _ _ _ _ => True) (Admits' := fun _ _ => True) brief (fun _ => rfl) (fun _ => rfl) fun _ => rfl).serves⟩
variable (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (pasted X part mode made model safeguard proof) each Any)
include short
theorem indexedServes (honest : ∀ h name, X.Honest h (index.evaluate h name) (key name).1) {α} (below : Completeness R.withLinks (directLinks part Fits provider place key).argument (renewing links N turns) α) :
    Completeness R'.withLinks (Indexed.linking X part Fits provider key index).argument (renewing links N turns) α := by
  have brief : Brief X index (part := part) endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (wraps Fits provider key brief turns).completeness (carried same brief) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (Indexed.Proof.run_verify ..)).2 ?_
  replace yes := (passes_iff (Keyed.Proof.Sound.run_verify ..)).1 yes
  have k := honest (endRule.on f) name; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : DeterministicOracleAlgorithm α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (none, _), yes => exact (congrArg (lastStep X part Fits _ _ _ _ _) (eval ..)).trans (isSome_unit.2 (pasted_passes k (isSome_unit.1 yes)))
  | some _, .inr (some _, _), yes =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
    exact (congrArg (lastStep X part Fits _ _ _ _ _) (eval ..)).trans (Bool.and_eq_true_iff.2 ⟨a, isSome_unit.2 (pasted_passes k (isSome_unit.1 b))⟩)
theorem indexedHides {S : (directLinks part Fits provider place key).Simulator Unit} {ζ} (below : ZeroKnowledge R.withLinks (directLinks part Fits provider place key).argument (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R'.withLinks (Indexed.linking X part Fits provider key index).argument (renewing links N turns) (Indexed.simulator X part Fits provider key index S).linked fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Brief X index (part := part) plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Brief X index (part := part) endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  obtain ⟨near, once⟩ := (wraps Fits provider key brief turns).zeroKnowledge (carried same brief) (simulates brief S) below model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (Indexed.linking X part Fits provider key index).argument (Indexed.simulator X part Fits provider key index S).linked model guard V Z =
      idealExp R'.withLinks (linkingBy X part Fits provider key index plainly).argument (Indexed.simulator X part Fits provider key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := real_same (Fits := Fits) (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end
open KL.Keyed.Once KL.Keyed.Once.Proof
variable {Y : Outer (Indexed.paired modes place)} {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {takes : (Bool → Paths.Indexed Tag) → Check Unit}
theorem aheadServes (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
    (short : ∀ x, FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h name, Y.inner.Honest h (index.evaluate h name) (key name).1) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness R.withLinks (heldLinks Y part Fits provider key place x).argument (renewing links N turns) 0) :
    Completeness R'.withLinks (Once.ahead Y part Fits provider key index).linking.argument (renewing links N turns) 0 := by
  have runs {modes : Modes M Weights Safeguard ℕ} {X : Sealing (Indexed.paired modes place)} {part Fits provider} (f) : (Indexed.argument X part Fits provider key index).index.run f = .pure (some (Indexed.Proof.keys X part Fits provider key index endRule (index.evaluate (endRule.on f)))) := by
    simp only [Indexed.argumentBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
  refine CommitKeys.completeness (fun f => ⟨_, runs f⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Keyed.Proof.Serving.opening (Fits := Fits) (key := fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)) (opens (Y := Y) opened) w s)) fun f names e => ?_
  · rw [open_run (keys := (Indexed.Proof.keys Y.inner part Fits _ key index endRule (index.evaluate (endRule.on f))).withCommitKeys) (by simp only [Linking.argument, CommitAndProve.run_bind, runs, PMF.pure_bind]; rfl), open_run (keys := (Keyed.Proof.Sound.keys ..).withCommitKeys) rfl]
    simp only [Argument.opens, Linking.argument, Indexed.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (pure_inj (e.symm.trans (runs f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let D := Y.direct x; let made := index.evaluate h
  refine ⟨(Indexed.linking (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key index).argument, ⟨fun s => .done ((Indexed.Proof.keys Y.inner part Fits _ key index endRule made).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Indexed.Proof.keys _ _ Fits _ key index endRule made).withCommitKeys, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩, indexedServes same (short x) (fun h name => (indexed h name).held D) (below x), fun p => ?_⟩
  iterate 2 · simp only [Linking.argument, CommitAndProve.run_bind, runs, PMF.pure_bind]; rfl
  · simp only [Argument.commits, Linking.argument, Indexed.argumentBy, Keyed.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, Indexed.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [(kept_steps f x st.2.2).2, PMF.bind_map]; rfl
    · simp only [Linking.argument, Indexed.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, pasted_held has]
      erw [(kept_steps f x st.2.2).1, PMF.bind_map]; rfl
  intro q _ keys a b
  have k : keys = Y.keys x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨(congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct (honest h).1.model (CommitKeys.decides_iff.1 a)),
    (congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct ((honest h).1.safeguard _ has) (CommitKeys.decides_iff.1 b))⟩, fun name request π yes => (passes_iff (run_ahead ..)).2 ?_⟩
  refine lastStep_held has honest (fun _ _ _ _ => request_held has D) (Eq.trans ?_ ((passes_iff (Indexed.Proof.run_verify ..)).1 yes))
  rcases request with _ | _ <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
omit same in
theorem upTo {K W G Rq Sh} {R : Relation K W G Rq Sh} {A : Argument 256 K W G Rq} {budget S ζ ζ'} (k : ZeroKnowledge R A budget S ζ) (small : ∀ q ≤ 2 ^ 64, ζ q ≤ ζ') : ZeroKnowledge R A budget S fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 :=
  fun w s t V Z fair few => (k w s t V Z fair few).imp_left fun near => by
    dsimp only; split; · exact near.trans (small _ ‹_›)
    exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
theorem aheadHides {n m} (once : FewAlg Y.make n Any)
    (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
    (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any) {S : (Indexed.directLinks part Fits (serving Y part provider) place key).Simulator Unit} {ζ}
    (hidden : ZeroKnowledge R.withLinks (Indexed.directLinks part Fits (serving Y part provider) place key).argument (renewing links N turns) S.linked ζ) : let O := Once.ahead Y part Fits provider key index
    ZeroKnowledge R'.withLinks O.linking.argument (renewing links N turns) (O.simulator (Indexed.simulator _ part Fits _ key index S)).linked fun q => ζ (q + (n + 2 * (n + m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  intro O
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
    FewAlg.bind once (fun x _ => ⟨fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
  exact CommitKeys.zeroKnowledge (fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl⟩) brief (indexedHides same short hidden)
end KL.Keyed.Fitting
