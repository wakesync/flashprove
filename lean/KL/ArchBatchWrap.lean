-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrap.lean: completeness and zero knowledge of batches under the indexer's seals, from those where keys name tags. After KL/PathsSchemeWrap. -/
import KL.ArchBatchSystem
noncomputable section
namespace CommitAndProve
variable {Rq Own : Type} {f : Oracle 256}
/-- What all marked clients say. -/
def allMarked (tells : Rq → Own → Bool) : List (Rq × ℕ) → List Own → Bool
  | [], [] => true
  | member :: rest, own :: others => tells member.1 own && allMarked tells rest others
  | _, _ => false
theorem run_eachMarked {check : Rq → Own → OracleAlgorithm 256 Bool} {tells} (e : ∀ r o, (check r o).run f = .pure (tells r o)) : ∀ l os, (eachMarked check l os).run f = .pure (allMarked tells l os)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: l, _ :: os => by simp only [eachMarked, allMarked, run_bind, e, run_eachMarked e l os, PMF.pure_bind, OracleAlgorithm.run]
theorem allMarked_mono {tells tells' : Rq → Own → Bool} (k : ∀ r o, tells r o → tells' r o) : ∀ l os, allMarked tells l os → allMarked tells' l os
  | [], [], _ => rfl
  | _ :: l, _ :: os, y => let ⟨a, b⟩ := Bool.and_eq_true_iff.1 y; Bool.and_eq_true_iff.2 ⟨k _ _ a, allMarked_mono k l os b⟩
theorem allMarked_mem {tells : Rq → Own → Bool} : ∀ {l os}, allMarked tells l os → ∀ i : ℕ, ∀ m ∈ l[i]?, ∃ o ∈ os[i]?, tells m.1 o
  | _ :: _, o :: _, y, 0, _, e => by cases e; exact ⟨o, rfl, (Bool.and_eq_true_iff.1 y).1⟩
  | _ :: _, _ :: _, y, i + 1, m, e => allMarked_mem (Bool.and_eq_true_iff.1 y).2 i m e
end CommitAndProve
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf allMarked run_eachMarked allMarked_mono)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {X : Sealing (Indexed.paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)}
/-- The same claims where keys name a tag. -/
def withTags {Rq : Type} (Tag : Type) (R : Relation Key Weights Safeguard Rq Unit) : Relation (Key × Tag) Weights Safeguard Rq Unit := ⟨(R.holds ·.1), (R.takes ·.1), fun _ _ _ _ => ()⟩
variable (modes part Fits provider) in
abbrev directLinked {Key : Type} (key : Key → M) := (directBatches modes part Fits provider key).linking (directLinks modes part Fits provider key)
variable (X part Fits provider key index) in
abbrev indexedLinked (rule) := (indexedBatchesBy X part Fits provider key index rule).linking (indexedLinksBy X part Fits provider key index rule)
namespace Proof
/-- What step 7 with links says to a batch, at any checks of links and requests. -/
def batchStep (h : Hash) (links : Sealed → Sealed → Link → Check Unit) (check : Sealed → Sealed → Asked → Keyed.Proof → Check Unit) (model safeguard : Sealed) : Option (BatchOf Asked) → Link ⊕ (Option Link × Shared × List Own) → Bool
  | none, .inl link => (Check.at h (links model safeguard link)).isSome
  | some batch, .inr (none, π) => allMarked (fun r o => (Check.at h (check model safeguard r (proofFor π.1 o))).isSome) batch.marked π.2
  | some batch, .inr (some link, π) => (Check.at h (links model safeguard link)).isSome && allMarked (fun r o => (Check.at h (check (model.1, link.1.1) (safeguard.1, link.1.2) r (proofFor π.1 o))).isSome) batch.marked π.2
  | _, _ => false
theorem batchStep_iff {h links check} {model safeguard : Sealed} {batch link π} : batchStep h links check model safeguard (some batch) (.inr (link, π)) = true ↔ (∀ l ∈ link, Check.at h (links model safeguard l) = some ()) ∧
    allMarked (fun r o => (Check.at h (check (model.1, link.elim model.2 (·.1.1)) (safeguard.1, link.elim safeguard.2 (·.1.2)) r (proofFor π.1 o))).isSome) batch.marked π.2 := by
  cases link
  · exact ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [batchStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.elim_some]
theorem linked_run {f : Hash} {a : Check Unit} {b : OracleAlgorithm 256 Bool} {y} (e : b.run f = .pure y) : ((decides a).bind fun u => b.bind fun v => .pure (u && v)).run f = .pure ((Check.at (endRule.on f) a).isSome && y) := by
  simp only [CommitAndProve.run_bind, run_decides, e, PMF.pure_bind, OracleAlgorithm.run]
theorem run_direct {Key} {key : Key → M} (f : Hash) (mode) (model safeguard : Sealed) : ∀ batch π, ((directLinked modes part Fits provider key).argument.verify (((), ()), mode) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (checkLink (part := part)) (fun m g r => Keyed.checkRequest modes part Fits mode r.score m g r.request) model safeguard batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
theorem run_indexed (rule) (f : Hash) (vk) (model safeguard : Sealed) : ∀ batch π, ((indexedLinked X part Fits provider key index rule).argument.verify (((), ()), vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (checkLink (part := part)) (fun m g r => Indexed.checkRequest X part Fits (vk.1, vk.2.1) vk.2.2 r.score m g r.request) model safeguard batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
/-- Pasting reads no client's part. -/
theorem pasted_eq (h mode made model safeguard shared own) : (Indexed.pasted X part mode made model safeguard (proofFor shared own)).evaluate h = proofFor ((pasted X part mode made model safeguard shared).evaluate h) own := by
  simp only [pasted, Indexed.pasted, Indexed.onHeads, through_evaluate_bind, evaluate_bind, evaluate_pure]; rfl
variable (X part Fits provider key index) in
def keys (rule) (made : Key → Paths.Indexed Tag) : (indexedBy X part Fits provider key index rule).Keys := (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed))
variable (X index) in
structure Brief (rule : HashRule) (first each : ℕ) : Prop where
  index : FewAlg (index.underRule rule) first Any
  paste : ∀ mode made model safeguard shared, FewAlg ((pasted X part mode made model safeguard shared).underRule rule) each Any
variable (Fits provider key) in
def wraps {rule first each} (brief : Brief X index (part := part) rule first each) (turns : ℕ) :
    Wraps (directLinked modes part Fits provider (tagged place key)).argument (indexedLinked X part Fits provider key index rule).argument where
  Held := Key → Paths.Indexed Tag
  names := Argument.Keys.withCommitKeys (A := direct modes part Fits provider (tagged place key)) (((), ()), fun name => (tagged place key name, tagged place key name))
  index := index.underRule rule
  keys made := (keys X part Fits provider key index rule made).withCommitKeys
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, π) => let pk := (start.1.2 x.1).1.2; let now := heads start.2 link
      ((pasted X part pk.1 pk.2 now.1 now.2 π.1).underRule rule).bind fun shared => .done (.inr (link, shared, π.2))
  state _ files st := (st.1, heads files st.1, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := ⟨few_of brief.index, fun | _, _, .inl _ => trivial | _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f made model guard := by
    simp only [Argument.commits, Linking.argument, Batching.argument, indexedBy, Indexed.argumentBy, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [Linking.argument, Batching.linking, indexedLinksBy, Indexed.linkingBy, directLinks, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]; rfl
    · simp only [Linking.argument, Batching.argument, indexedBatchesBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns links N : ℕ} (brief : Brief X index (part := part) rule first each) {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
theorem carries : (wraps Fits provider key brief turns).Carries (withTags Tag R).withLinks R.withLinks (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index (part := part) plainly first each) (S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit) :
    (wraps Fits provider key brief turns).Simulates S.linked (indexedSimulator X part Fits provider key index S).linked where
  state made files st := (st.1, made, heads files st.1, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := S.linked.answer) (none, ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [Linking.Simulator.linked, indexedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [Linking.Simulator.linked, indexedSimulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : DeterministicOracleAlgorithm Shared) (own : List Own) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) (fun shared => (.inr (st.1, shared, own) : Link ⊕ (Option Link × Shared × List Own))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [Linking.Simulator.linked, indexedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 rfl
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Brief X index (part := part) rule first each) {first' each'} (brief' : Brief X index (part := part) endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (indexedLinked X part Fits provider key index endRule).argument model guard V Z).run h = (realExp (indexedLinked X part Fits provider key index rule).argument model guard V Z).run h := by
  have v : (wraps Fits provider key brief' 0).index.evaluate h = (wraps Fits provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps Fits provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps Fits provider key brief' 0) h), v]
  let A r := (indexedLinked X part Fits provider key index r).argument
  have k (all : (A rule).Keys) : (fun s (x : Key × Option (BatchOf Asked)) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, Linking.argument, Batching.argument, indexedBatchesBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
theorem ideal_same (rule rule') (S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit) (model guard V Z) :
    idealExp R.withLinks (indexedLinked X part Fits provider key index rule).argument (indexedSimulator X part Fits provider key index S).linked model guard V Z =
      idealExp R.withLinks (indexedLinked X part Fits provider key index rule').argument (indexedSimulator X part Fits provider key index S).linked model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  refine congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ ⟨_, x⟩ => ?_)))
  cases x <;> simp only [Linking.Simulator.linked, Relation.withLinks, Option.map] <;> rfl
theorem near_ruled {α} {a b : OracleAlgorithm 256 α} {c : PMF α} {ζ} (same : ∀ h, endRule.on h = h → a.run h = b.run h) (near : CommitAndProve.SD (fun T => CommitAndProve.Pr b fun _ => T) (prob c) ≤ ζ) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr a fun _ => T) (prob c) ≤ ζ + 1 / 2 ^ 250 := iSup_le fun T => by
  obtain ⟨u, v⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely same T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 v).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 u) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (same h e).symm) T)
theorem brief_of {first each} (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any) :
    Brief X index (part := part) plainly first each ∧ Brief X index (part := part) endRule (first * 2 ^ 41) (each * 2 ^ 41) :=
  have k mode made model safeguard shared : FewAlg (pasted X part mode made model safeguard shared) each Any := FewAlg.bind (short.2 ..) (fun _ _ => trivial) le_rfl
  ⟨⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ _ => (plainly_eq _).symm ▸ k ..⟩, few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (k ..)⟩
end Proof
open KL.Keyed.InBatches.Proof
variable {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
  (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any)
include short
theorem indexedServes (honest : ∀ h name, X.Honest h (index.evaluate h name) (key name)) {α} (below : Completeness (withTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) α) :
    Completeness R.withLinks (indexedLinked X part Fits provider key index endRule).argument (renewing links N turns) α := by
  have brief := (brief_of short).2
  refine (wraps Fits provider key brief turns).completeness (carries brief) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, Batching.argument, indexedBy, Indexed.argumentBy, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (run_indexed ..)).2 ?_
  replace yes := (passes_iff (run_direct ..)).1 yes
  have k := honest (endRule.on f) name; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : DeterministicOracleAlgorithm α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (link, _), yes =>
    obtain ⟨a, b⟩ := batchStep_iff.1 yes
    exact (congrArg (batchStep _ _ _ _ _ _) (eval ..)).trans (batchStep_iff.2 ⟨a, allMarked_mono (fun _ _ y => isSome_unit.2 ((congrArg (Check.at _ <| Indexed.checkRequest _ _ _ _ _ _ _ _ _ ·) (pasted_eq ..)).symm.trans (pasted_passes k (isSome_unit.1 y)))) _ _ b⟩)
attribute [local irreducible] endRule realExp idealExp in
theorem indexedHides {S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit} {ζ} (below : ZeroKnowledge (withTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R.withLinks (indexedLinked X part Fits provider key index endRule).argument (renewing links N turns) (indexedSimulator X part Fits provider key index S).linked
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (wraps Fits provider key brief turns).zeroKnowledge (carries brief) (simulates brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨near_ruled (fun h e => real_same brief brief' e.symm model guard V Z) near, once⟩
end KL.Keyed.InBatches
