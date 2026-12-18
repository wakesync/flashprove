-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeLate.lean: the steps of KL/KeyedNotion.lean where keys are names, the prover indexes for each request, and the proof brings the seal, which the verifier checks. So keys may come at any time. -/
import KL.PathsSchemeWrap
import KL.PathsLazy
noncomputable section
namespace KL.Keyed.Late
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed Indexed.Proof
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (X : Sealing (paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode × ℕ)
/-- **Step 7.** The seal in the proof is checked, and the batch opens the index under its root. -/
def checkRequest (vk : Mode × ℕ) (model safeguard : Sealed) (request : Request) (proof : (Tag × Bytes) × Keyed.Proof) : Check Unit := do
  X.take (vk.1, proof.1.1) proof.1.2
  Indexed.checkRequest X part Fits (vk.1, proof.1.1) proof.1.2 vk.2 model safeguard request proof.2
def argumentBy (rule : HashRule) : Argument 256 Key Weights Safeguard Request := let A := direct part Fits provider place key
  { A with
    ProverKey := Mode × ℕ
    VerifierKey := Mode × ℕ
    Proof := (Tag × Bytes) × Keyed.Proof
    ModelState := Sealed × A.ModelState
    State := (Sealed × Sealed) × A.State
    index := .pure (some (((), ()), fun name => (key name, key name)))
    commitModel := fun _ weights => (A.commitModel () weights).bind fun out => .pure (out.1, out.2.1, out.1, out.2.2)
    commitSafeguards := fun _ st safeguard => (A.commitSafeguards () st.2 safeguard).bind fun out => .pure (out.1, out.2.1, (st.1, out.1), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => (reading rule (X.make pk.1)).bind fun made => (A.prove (place (pk.1, made.tag), pk.2) st.2 request).bind fun out =>
      (reading rule (pasted X part pk.1 made st.1.1 st.1.2 out.1)).bind fun proof => .pure (((made.tag, made.sealed), proof), st.1, out.2)
    verify := fun vk model safeguard request proof => decides (checkRequest X part Fits vk model safeguard request proof) }
def linkingBy (rule : HashRule) : Linking (argumentBy X part Fits provider key rule) := let L := directLinks part Fits provider place key
  { Link := Bytes × Bytes
    LinkProof := Bytes × Bytes
    renew := fun _ st => (L.renew ((), ()) st.2).bind fun out => .pure (out.1, out.2.1, ((st.1.1.1, out.1.1), (st.1.2.1, out.1.2)), out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link request proof => decides (checkRequest X part Fits vk (model.1, link.1) (safeguard.1, link.2) request proof) }
/-- **The argument and its links.** -/
abbrev argument := argumentBy X part Fits provider key endRule
abbrev linking := linkingBy X part Fits provider key endRule
def extractor (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) :
    CommitAndProve.Preprocessing.Extractor (argument X part Fits provider key) := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
open CommitAndProve.Preprocessing.Wrap (on) in
/-- **The simulator** runs that of Keyed.argument, and indexes and pastes on its answers. -/
def simulator {rule} (S : (directLinks part Fits provider place key).Simulator Unit) : (linkingBy X part Fits provider key rule).Simulator Unit where
  State := (Sealed × Sealed) × S.State
  start := S.start.map (Option.map fun ((_, files), st) => (((((), ()), fun name => (key name, key name)), files), (files.1.1, files.2.1), st))
  answer := fun (heads, st) input => (S.answer st input).map fun out => (out.1, heads, out.2)
  prove := fun (heads, st) (name, request) _ => (on S.answer (X.make (key name).1) st).bind fun (made, _, st) => (S.prove st ((name, made.tag), request) ()).bind fun out =>
    (on S.answer (pasted X part (key name).1 made heads.1 heads.2 out.1) out.2).map fun (proof, _, st) => (((made.tag, made.sealed), proof), heads, st)
  renew := fun (heads, st) => (S.renew st).map fun out => (out.1, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
variable {X part Fits provider key}
namespace Proof
variable (X) in
structure Brief (rule : HashRule) (first each : ℕ) : Prop where
  index : ∀ mode, FewAlg ((X.make mode).underRule rule) first Any
  paste : ∀ mode made model safeguard proof, FewAlg ((pasted X part mode made model safeguard proof).underRule rule) each Any
variable (Fits provider key) in
def namesBy (rule) : (argumentBy X part Fits provider key rule).Keys := (((), ()), fun name => (key name, key name))
variable (Fits provider key) in
def lazily (tag : Tag) {rule first each} (brief : Brief X (part := part) rule first each) (turns : ℕ) : Lazily (directLinks part Fits provider place key).argument (linkingBy X part Fits provider key rule).argument where
  Held := Paths.Indexed Tag
  names := (Keyed.Proof.Sound.keys ..).withCommitKeys
  names' := (namesBy Fits provider key rule).withCommitKeys
  published := id
  index x := x.2.elim (.done ⟨tag, [], default, default⟩) fun _ => (X.make (key x.1).1).underRule rule
  up made name := (name, made.tag)
  down := Prod.fst
  paste files made x := fun
    | .inl link => .done (.inl link)
    | .inr (link, proof) => let now := heads files link; ((pasted X part (key x.1).1 made now.1 now.2 proof).underRule rule).bind fun proof => .done (.inr (link, (made.tag, made.sealed), proof))
  state files st := (st.1, heads files st.1, st.2)
  first := first
  each := each
  turns := turns
  named := ⟨rfl, rfl⟩
  same _ _ := rfl
  few := ⟨fun | (_, none) => trivial | (_, some _) => few_of (brief.index _), fun | _, _, _, .inl _ => trivial | _, _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f model guard := by
    simp only [Argument.commits, Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f files st name request := by
    cases request
    · simp only [Linking.argument, linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      rfl
    · simp only [Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule, Option.elim_some]
      rfl
variable {tag : Tag} {rule : HashRule} {first each turns links N : ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {Admits : Mode → List ClientRequest → Prop} {Admits' : M → List ClientRequest → Prop}
theorem carries (brief : Brief X (part := part) rule first each) (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1) :
    (lazily Fits provider key tag brief turns).Carries (relation (fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)) Valid' IsVerdict' Admits').withLinks (relation key Valid IsVerdict Admits).withLinks
      (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun all name w s r right r' m => ?_, fun all name r taken r' m => (congrFun (admits _) _).mpr (taken r' m), fun _ _ _ _ _ => rfl, fun all served x serves => ?_, fun _ _ serves => serves.1⟩
  · have := right r' m; simp only [relation, valid, verdict] at this ⊢; exact this
  · obtain ⟨_, request⟩ := x
    simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
    exact serves
def simulates (brief : Brief X (part := part) plainly first each) (S : (directLinks part Fits provider place key).Simulator Unit) :
    (lazily Fits provider key tag brief turns).Simulates (relation key Valid IsVerdict Admits).withLinks S.linked (simulator X part Fits provider key S).linked where
  state files st := (st.1, heads files st.1, st.2)
  start := by simp only [Linking.Simulator.linked, simulator, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [Linking.Simulator.linked, simulator, PMF.map_comp]; rfl
  prove files st x _ _ := by
    have k {α β} (g : α → β) (d : DeterministicOracleAlgorithm α) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) g d s
    have j (d : DeterministicOracleAlgorithm (Paths.Indexed Tag)) (s) := k id d s
    simp only [id, bind_done] at j
    obtain ⟨name, _ | request⟩ := x <;>
      simp only [Relation.withLinks, Option.map_none, Option.map_some, Linking.Simulator.linked, simulator, lazily, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map, Option.elim, PMF.pure_bind] at k j ⊢
    · rfl
    erw [j, PMF.bind_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun o => ?_))
    erw [k, PMF.map_comp]; rfl
variable (X part Fits) in
def lastStep (hash : Hash) (vk : Mode × ℕ) (model safeguard : Sealed) (request : Option Request) : Link ⊕ (Option Link × (Tag × Bytes) × Keyed.Proof) → Bool
  | .inl link => request.isNone && (Check.at hash (checkLink (part := part) model safeguard link)).isSome
  | .inr (link, own, proof) => (Check.at hash (X.take (vk.1, own.1) own.2)).isSome && Indexed.Proof.lastStep X part Fits hash (vk, own) model safeguard request (.inr (link, proof))
theorem run_verify (hash : Hash) (vk) (model safeguard : Sealed) : ∀ request proof,
    ((linking X part Fits provider key).argument.verify (((), ()), vk) model safeguard request proof).run hash = PMF.pure (lastStep X part Fits (endRule.on hash) vk model safeguard request proof) := by
  have one {h vk m g r π} : (Check.at h (checkRequest X part Fits vk m g r π)).isSome = ((Check.at h (X.take (vk.1, π.1.1) π.1.2)).isSome && (Check.at h (Indexed.checkRequest X part Fits (vk.1, π.1.1) π.1.2 vk.2 m g r π.2)).isSome) := by
    rw [checkRequest, Check.at_bind]; cases Check.at h (X.take ..) <;> rfl
  rintro (_ | r) (_ | ⟨_ | l, π⟩)
  · exact run_decides ..
  · exact congrArg PMF.pure (Bool.and_false _).symm
  · exact congrArg PMF.pure (Bool.and_false _).symm
  · rfl
  · exact (run_decides ..).trans (congrArg PMF.pure one)
  refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
  exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure ((congrArg (_ && ·) one).trans (Bool.and_left_comm ..)))))
theorem real_same {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (linking X part Fits provider key).argument model guard V Z).run h = (realExp (linkingBy X part Fits provider key rule).argument model guard V Z).run h := by
  rw [Wraps.real_run (keys := (namesBy Fits provider key endRule).withCommitKeys) rfl, Wraps.real_run (keys := (namesBy Fits provider key rule).withCommitKeys) rfl]
  let A r := (linkingBy X part Fits provider key r).argument
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, Linking.argument, argumentBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
end Proof
open KL.Keyed.Late.Proof
variable {first each turns links N : ℕ} {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {Admits : Mode → List ClientRequest → Prop} {Admits' : M → List ClientRequest → Prop} {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞}
local notation "R" => Relation.withLinks (relation (fun name : Key × Tag => (place (Prod.fst (key (Prod.fst name)), Prod.snd name), Prod.snd (key (Prod.fst name)))) Valid' IsVerdict' Admits')
local notation "B" => Linking.argument (directLinks part Fits provider place key)
variable (tag : Tag) (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1)
  (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (pasted X part mode made model safeguard proof) each Any)
include tag valid verdict admits short
theorem completeness (honest : ∀ h mode, X.Honest h ((X.make mode).evaluate h) mode) {α} (below : Completeness R B (renewing links N turns) α) :
    Completeness (relation key Valid IsVerdict Admits).withLinks (linking X part Fits provider key).argument (renewing links N turns) α := by
  have brief : Brief X (part := part) endRule _ _ := ⟨fun _ => few_ruled rule_few (short.1 _), fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (lazily Fits provider key tag brief turns).completeness (carries brief valid verdict admits) below (fun f model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (Proof.run_verify ..)).2 ?_
  replace yes := (passes_iff (Keyed.Proof.Sound.run_verify ..)).1 yes
  have k := honest (endRule.on f) (key name).1; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : DeterministicOracleAlgorithm α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (none, _), yes => exact (congrArg (Proof.lastStep X part Fits _ _ _ _ _) (eval ..)).trans (Bool.and_eq_true_iff.2 ⟨isSome_unit.2 k.taken, isSome_unit.2 (pasted_passes k (isSome_unit.1 yes))⟩)
  | some _, .inr (some _, _), yes =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
    exact (congrArg (Proof.lastStep X part Fits _ _ _ _ _) (eval ..)).trans (Bool.and_eq_true_iff.2 ⟨isSome_unit.2 k.taken, Bool.and_eq_true_iff.2 ⟨a, isSome_unit.2 (pasted_passes k (isSome_unit.1 b))⟩⟩)
theorem zeroKnowledge {S : (directLinks part Fits provider place key).Simulator Unit} {ζ} (below : ZeroKnowledge R B (renewing links N turns) S.linked ζ) :
    ZeroKnowledge (relation key Valid IsVerdict Admits).withLinks (linking X part Fits provider key).argument (renewing links N turns) (simulator X part Fits provider key S).linked
      fun queries => ζ (queries + turns * (each + first)) + 1 / 2 ^ 250 := by
  have brief : Brief X (part := part) plainly first each := ⟨fun _ => (plainly_eq _).symm ▸ short.1 _, fun _ _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (lazily Fits provider key tag brief turns).zeroKnowledge (carries brief valid verdict admits) (simulates brief S) below model guard t V Z fair bound
  have ideal : idealExp (relation key Valid IsVerdict Admits).withLinks (linking X part Fits provider key).argument (simulator X part Fits provider key S).linked model guard V Z =
      idealExp (relation key Valid IsVerdict Admits).withLinks (linkingBy X part Fits provider key plainly).argument (simulator X part Fits provider key S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := Proof.real_same (X := X) (Fits := Fits) (provider := provider) (key := key) (rule := plainly) (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end KL.Keyed.Late
