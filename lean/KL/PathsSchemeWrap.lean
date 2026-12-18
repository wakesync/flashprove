-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeWrap.lean: completeness, binding and zero knowledge of the argument with an indexer, from those of the argument whose keys name tags. -/
import KL.PathsSchemeSound
import KL.PathsWrap
import KL.KeyedHides
import KL.WorkPaid
noncomputable section
namespace KL.Keyed.Indexed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {X : Sealing (paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)}
namespace Proof
variable {α β : Type}
theorem alg_eq : ∀ d : DeterministicOracleAlgorithm α, Wrap.alg d = d.asExperimentStep.toCommitAndProve
  | .done _ => rfl
  | .query q k => congrArg (OracleAlgorithm.query q) (funext fun r => alg_eq (k r))
theorem few_of {Q} : ∀ {d : DeterministicOracleAlgorithm α} {n}, FewAlg d n Q → Wrap.Few d n
  | .done _, _, _ => trivial
  | .query .., 0, h => nomatch h.1
  | .query .., _ + 1, h => fun r => few_of (h.2 r)
theorem rule_few (x) : FewAlg (endRule x) (2 ^ 41) Any := by
  unfold endRule; split; · exact ⟨by positivity, fun _ => trivial⟩
  rename_i bits e
  have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
  have : 2 ^ (bits + 9) ≤ 2 ^ 41 := Nat.pow_le_pow_right (by decide) (by omega)
  have : 0 < 2 ^ (bits + 9) := by positivity
  refine FewAlg.bind (Credit.few_none ..) (fun b _ => ?_) (by unfold lastNumber; omega)
  cases b; exacts [⟨by unfold lastNumber; omega, fun _ => trivial⟩, trivial]
theorem few_ruled {rule : HashRule} {c} (each : ∀ x, FewAlg (rule x) c Any) {Q} : ∀ {d : DeterministicOracleAlgorithm α} {n}, FewAlg d n Q → FewAlg (d.underRule rule) (n * c) Any
  | .done _, _, _ => trivial
  | .query .., 0, h => nomatch h.1
  | .query .., n + 1, h => FewAlg.bind (each _) (fun r _ => (few_ruled each (h.2 r)).mono (fun _ => id) (by simp [Nat.succ_mul])) (by rw [Nat.succ_mul]; omega)
/-- The rule that asks the hash function itself. -/
def plainly : HashRule := fun input => .query input .done
theorem on_map {St St' : Type} {answer : St → _ → PMF (_ × St)} {answer' : St' → _ → PMF (_ × St')} (f : St → St') (same : ∀ s q, answer' (f s) q = (answer s q).map fun o => (o.1, f o.2)) (g : α → β) :
    ∀ (d : DeterministicOracleAlgorithm α) s, Wrap.on answer' (d.bind fun a => .done (g a)) (f s) = (Wrap.on answer d s).map fun r => (g r.1, r.2.1, f r.2.2)
  | .done _, _ => by simp only [DeterministicOracleAlgorithm.bind, Wrap.on, PMF.pure_map]
  | .query q k, s => by
    simp only [DeterministicOracleAlgorithm.bind, Wrap.on, same, PMF.bind_map, PMF.map_bind, Function.comp_def, on_map f same g, PMF.map_comp]
theorem bind_done : ∀ d : DeterministicOracleAlgorithm α, (d.bind fun a => .done a) = d
  | .done _ => rfl
  | .query q k => congrArg (DeterministicOracleAlgorithm.query q) (funext fun r => bind_done (k r))
theorem plainly_eq : ∀ d : DeterministicOracleAlgorithm α, d.underRule plainly = d
  | .done _ => rfl
  | .query q k => congrArg (DeterministicOracleAlgorithm.query q) (funext fun r => plainly_eq (k r))
def heads (files : (Sealed × Bytes) × Sealed × Bytes) (link : Option Link) : Sealed × Sealed := ((files.1.1.1, link.elim files.1.1.2 (·.1.1)), files.2.1.1, link.elim files.2.1.2 (·.1.2))
variable (X index) in
structure Brief (rule : HashRule) (first each : ℕ) : Prop where
  index : FewAlg (index.underRule rule) first Any
  paste : ∀ mode made model safeguard proof, FewAlg ((pasted X part mode made model safeguard proof).underRule rule) each Any
variable (Fits provider key) in
def wraps {rule first each} (brief : Brief X index (part := part) rule first each) (turns : ℕ) :
    Wraps (directLinks part Fits provider place key).argument (linkingBy X part Fits provider key index rule).argument where
  Held := Key → Paths.Indexed Tag
  names := (Keyed.Proof.Sound.keys ..).withCommitKeys
  index := index.underRule rule
  keys made := (keys X part Fits provider key index rule made).withCommitKeys
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, proof) => let pk := (start.1.2 x.1).1.2; let now := heads start.2 link
      ((pasted X part pk.1.1 pk.2 now.1 now.2 proof).underRule rule).bind fun proof => .done (.inr (link, proof))
  state _ files st := (st.1, heads files st.1, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := ⟨few_of brief.index, fun | _, _, .inl _ => trivial | _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f made model guard := by
    simp only [Argument.commits, Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [Linking.argument, linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      rfl
    · simp only [Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns links N : ℕ} (brief : Brief X index (part := part) rule first each)
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {Admits : Mode → List ClientRequest → Prop} {Admits' : M → List ClientRequest → Prop}
theorem carries (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1) :
    (wraps Fits provider key brief turns).Carries (relation (fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)) Valid' IsVerdict' Admits').withLinks (relation key Valid IsVerdict Admits).withLinks
      (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun all name w s r right r' m => ?_, fun all name r taken r' m => (congrFun (admits _) _).mpr (taken r' m), fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  · have := right r' m; simp only [relation, valid, verdict] at this ⊢; exact this
  · obtain ⟨_, request⟩ := x
    simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
    exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index (part := part) plainly first each) (S : (directLinks part Fits provider place key).Simulator Unit) :
    (wraps Fits provider key brief turns).Simulates S.linked (simulator X part Fits provider key index S).linked where
  state made files st := (st.1, made, heads files st.1, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := S.linked.answer) (none, ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [Linking.Simulator.linked, simulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [Linking.Simulator.linked, simulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : DeterministicOracleAlgorithm Keyed.Proof) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) (fun proof => (.inr (st.1, proof) : Link ⊕ (Option Link × Keyed.Proof))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [Linking.Simulator.linked, simulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 rfl
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem passes_iff {f} {check : OracleAlgorithm 256 Bool} {b} (e : check.run f = .pure b) : CommitAndProve.Preprocessing.Passes f check ↔ b = true := by
  rw [CommitAndProve.Preprocessing.Passes, PrCoins, e, CommitAndProve.prob_pure]; cases b <;> simp
/-- What passes where the index is held passes, pasted, under the indexer's seal. -/
theorem pasted_passes {h mode made scoreClass} (honest : X.Honest h made mode) {model safeguard request proof}
    (yes : Check.at h (Keyed.checkRequest modes part Fits (place (mode, made.tag)) scoreClass model safeguard request proof) = some ()) :
    Check.at h (checkRequest X part Fits (mode, made.tag) made.sealed scoreClass model safeguard request ((pasted X part mode made model safeguard proof).evaluate h)) = some () := by
  have : Fits (place (mode, made.tag)) (scoreClass :: request.words) request.reply ∧ ∃ found, let q := (onHeads part model safeguard proof).evaluate h
      Check.at h ((modes.at (place (mode, made.tag))).checkBatch (model.1, safeguard.1) q.1 q.2) = some found ∧ Check.at h (asClient _ false (scoreClass :: request.words) request.reply proof.client found) = some () ∧
      ∀ bits ∈ request.bits, ∃ verdicts, Check.at h ((modes.at (place (mode, made.tag))).readSome proof.evidence found) = some verdicts ∧ verdicts.lookup (number ((proof.client.drop 1).take 4)) = some bits := by
    unfold Keyed.checkRequest at yes; revert yes
    rcases request.bits with _ | bits <;>
      simp only [client_eq, Protocol.bitCheckSome, Check.at_bind, Check.at_guard, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.mem_def, reduceCtorEq,
        Option.some.injEq, and_true, forall_eq', IsEmpty.forall_iff, implies_true, onHeads, evaluate_bind, evaluate_pure]
    · exact fun ⟨_, x, _, y, z⟩ => ⟨x, _, z⟩
    · exact fun ⟨_, x, _, ⟨y, z, u⟩, v, ⟨_, a, b⟩, c⟩ => ⟨x, y, z, u, v, Option.some.inj (z.symm.trans a) ▸ b, c⟩
  obtain ⟨fits, found, batch, rest⟩ := this
  refine request_iff.2 ⟨fits, found, ?_, ?_⟩
  · have := Key.paste_passes honest.fits honest.fills honest.root batch; rw [← honest.tree] at this
    simp only [pasted, onHeads, evaluate_bind, evaluate_pure] at this ⊢; exact this
  · simp only [pasted, evaluate_bind, evaluate_pure]; exact rest
theorem rarely {a b : OracleAlgorithm 256 α} (same : ∀ h, endRule.on h = h → a.run h = b.run h) (E : Set α) : CommitAndProve.Pr a (fun _ => E) ≤ CommitAndProve.Pr b (fun _ => E) + 1 / 2 ^ 250 := by
  have := endRule_rare.prob (a := .ofCommitAndProve a) (a₀ := .ofCommitAndProve b) (fun h e => by simp only [RandomizedOracleAlgorithm.run_ofCommitAndProve, same h e]) E
  simp only [Prob, RandomizedOracleAlgorithm.run_ofCommitAndProve, eventProbability_eq] at this; exact this
theorem real_same (brief : Brief X index (part := part) rule first each) {first' each'} (brief' : Brief X index (part := part) endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (linking X part Fits provider key index).argument model guard V Z).run h = (realExp (linkingBy X part Fits provider key index rule).argument model guard V Z).run h := by
  have v : (wraps Fits provider key brief' 0).index.evaluate h = (wraps Fits provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps Fits provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps Fits provider key brief' 0) h), v]
  let A r := (linkingBy X part Fits provider key index r).argument
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, Linking.argument, argumentBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
end Proof
open KL.Keyed.Indexed.Proof
variable {first first' each turns links N : ℕ} {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {Admits : Mode → List ClientRequest → Prop} {Admits' : M → List ClientRequest → Prop}
  (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1)
  (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (pasted X part mode made model safeguard proof) each Any)
local notation "R" => Relation.withLinks (relation (fun name : Key × Tag => (place (Prod.fst (key (Prod.fst name)), Prod.snd name), Prod.snd (key (Prod.fst name)))) Valid' IsVerdict' Admits')
local notation "B" => Linking.argument (directLinks part Fits provider place key)
include valid verdict admits short
theorem completeness (honest : ∀ h name, X.Honest h (index.evaluate h name) (key name).1) {α} (below : Completeness R B (renewing links N turns) α) :
    Completeness (relation key Valid IsVerdict Admits).withLinks (linking X part Fits provider key index).argument (renewing links N turns) α := by
  have brief : Brief X index (part := part) endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (wraps Fits provider key brief turns).completeness (carries brief valid verdict admits) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (Proof.run_verify ..)).2 ?_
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
theorem zeroKnowledge {S : (directLinks part Fits provider place key).Simulator Unit} {ζ} (below : ZeroKnowledge R B (renewing links N turns) S.linked ζ) :
    ZeroKnowledge (relation key Valid IsVerdict Admits).withLinks (linking X part Fits provider key index).argument (renewing links N turns) (simulator X part Fits provider key index S).linked
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Brief X index (part := part) plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Brief X index (part := part) endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  obtain ⟨near, once⟩ := (wraps Fits provider key brief turns).zeroKnowledge (carries brief valid verdict admits) (simulates brief S) below model guard t V Z fair bound
  have ideal : idealExp (relation key Valid IsVerdict Admits).withLinks (linking X part Fits provider key index).argument (simulator X part Fits provider key index S).linked model guard V Z =
      idealExp (relation key Valid IsVerdict Admits).withLinks (linkingBy X part Fits provider key index plainly).argument (simulator X part Fits provider key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := real_same (Fits := Fits) (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end KL.Keyed.Indexed
