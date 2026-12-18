-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchAnyLate.lean: batches where keys are names, the prover indexes for each batch, and the shared part brings the seal. Steps, and all four properties under commit keys. After KL/PathsSchemeLate and KL/ArchBatchSecure. No line-up is named. -/
import KL.ArchBatchSecure
import KL.ArchBatchPlaces
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.InBatches.Late
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf allMarked run_eachMarked allMarked_mono allMarked_mem)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof Keyed.Once Keyed.Once.Proof InBatches.Proof
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M}

/-! ## The steps -/

section
variable (X : Sealing (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode)
def argumentBy (rule : HashRule) : Argument 256 Key Weights Safeguard Asked := let A := Keyed.Late.argumentBy X part Fits provider (fun name => (key name, 0)) rule
  { A with
    ProverKey := Mode
    VerifierKey := Mode
    index := .pure (some (((), ()), fun name => (key name, key name)))
    prove := fun pk st asked => A.prove (pk, asked.score) st asked.request
    verify := fun vk model safeguard asked => A.verify (vk, asked.score) model safeguard asked.request }
def linksBy (rule : HashRule) : Linking (argumentBy X part Fits provider key rule) := let L := Keyed.Late.linkingBy X part Fits provider (fun name => (key name, 0)) rule
  { L with verifyOn := fun vk model safeguard link asked => L.verifyOn (vk, asked.score) model safeguard link asked.request }
/-- **Step 6 for a batch.** Tag and seal of the index go into the shared part. -/
def batchesBy (rule : HashRule) : Batching (argumentBy X part Fits provider key rule) where
  Shared := (Tag × Bytes) × Shared
  Own := Own
  prove pk st requests := (Indexed.reading rule (X.make pk)).bind fun made => ((directBatches modes part Fits provider (tagged place key)).prove (place (pk, made.tag)) st.2 requests).bind fun out =>
    (Indexed.reading rule (pasted X part pk made st.1.1 st.1.2 out.1.1)).bind fun shared => .pure ((((made.tag, made.sealed), shared), out.1.2), st.1, out.2)
  proof shared own := (shared.1, proofFor shared.2 own)
  place := placeOf
abbrev linkedBy (rule) := (batchesBy X part Fits provider key rule).linking (linksBy X part Fits provider key rule)
open CommitAndProve.Preprocessing.Wrap (on) in
def simulator {rule} (S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit) : (linkedBy X part Fits provider key rule).Simulator Unit where
  State := (Sealed × Sealed) × S.State
  start := S.start.map (Option.map fun ((_, files), st) => (((((), ()), fun name => (key name, key name)), files), (files.1.1, files.2.1), st))
  answer := fun (heads, st) input => (S.answer st input).map fun out => (out.1, heads, out.2)
  prove := fun (heads, st) (name, batch) _ => (on S.answer (X.make (key name)) st).bind fun (made, _, st) => (S.prove st ((name, made.tag), batch) ()).bind fun out =>
    (on S.answer (pasted X part (key name) made heads.1 heads.2 out.1.1) out.2).map fun (shared, _, st) => ((((made.tag, made.sealed), shared), out.1.2), heads, st)
  renew := fun (heads, st) => (S.renew st).map fun out => (out.1, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
end
section
variable (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode)
/-- The commit keys of Once.late. -/
def late : CommitKeys (linksBy Y.inner part Fits (serving Y part provider) key endRule) := { Once.late Y part Fits provider (fun name => (key name, 0)) with }
/-- **The argument with its links and batches, extractor and simulator.** -/
def batched (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) (inner : BySlot M) (turns : ℕ) : Batched 256 Key Weights Safeguard Asked Unit := let P := serving Y part provider
  (late Y part Fits provider key).batched (batchesBy Y.inner part Fits P key endRule) ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    (simulator Y.inner part Fits P key (directSimulator modes part Fits P (tagged place key) inner turns))
end

/-! ## Below the commit keys -/

section
variable {X : Sealing (Indexed.paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode}
namespace Proof
/-- The seal that a proof brings, and the proof without it. -/
def split (seal' : Tag × Bytes) : Link ⊕ (Option Link × ((Tag × Bytes) × Shared) × List Own) → (Tag × Bytes) × (Link ⊕ (Option Link × Shared × List Own))
  | .inl link => (seal', .inl link)
  | .inr (link, π) => (π.1.1, .inr (link, π.1.2, π.2))
variable (X part Fits) in
def check (mode : Mode) (seal' : Tag × Bytes) (m g : Sealed) (r : Asked) (π : Keyed.Proof) : Check Unit := Keyed.Late.checkRequest X part Fits (mode, r.score) m g r.request (seal', π)
theorem check_iff {h mode seal' m g r π} : Check.at h (check X part Fits mode seal' m g r π) = some () ↔
    Check.at h (X.take (mode, seal'.1) seal'.2) = some () ∧ Check.at h (Indexed.checkRequest X part Fits (mode, seal'.1) seal'.2 r.score m g r.request π) = some () :=
  ⟨fun y => let ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans y); ⟨u, v⟩, fun ⟨u, v⟩ => (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, u, v⟩)⟩
theorem run_linked (seal') (rule) (f : Hash) (vk) (model safeguard : Sealed) : ∀ batch π, ((linkedBy X part Fits provider key rule).argument.verify (((), ()), vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (checkLink (part := part)) (check X part Fits vk (split seal' π).1) model safeguard batch (split seal' π).2)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
variable (X part Fits provider key) in
def lateNames (rule) : (argumentBy X part Fits provider key rule).Keys := (((), ()), fun name => (key name, key name))
variable (X) in
structure Brief (rule : HashRule) (first each : ℕ) : Prop where
  index : ∀ mode, FewAlg ((X.make mode).underRule rule) first Any
  paste : ∀ mode made model safeguard shared, FewAlg ((pasted X part mode made model safeguard shared).underRule rule) each Any
variable (Fits provider key) in
def lazily (tag : Tag) {rule first each} (brief : Brief X (part := part) rule first each) (turns : ℕ) : Lazily (directLinked modes part Fits provider (tagged place key)).argument (linkedBy X part Fits provider key rule).argument where
  Held := Paths.Indexed Tag
  names := Argument.Keys.withCommitKeys (A := direct modes part Fits provider (tagged place key)) (((), ()), fun name => (tagged place key name, tagged place key name))
  names' := (lateNames X part Fits provider key rule).withCommitKeys
  published := id
  index x := x.2.elim (.done ⟨tag, [], default, default⟩) fun _ => (X.make (key x.1)).underRule rule
  up made name := (name, made.tag)
  down := Prod.fst
  paste files made x := fun
    | .inl link => .done (.inl link)
    | .inr (link, π) => let now := heads files link; ((pasted X part (key x.1) made now.1 now.2 π.1).underRule rule).bind fun shared => .done (.inr (link, ((made.tag, made.sealed), shared), π.2))
  state files st := (st.1, heads files st.1, st.2)
  first := first
  each := each
  turns := turns
  named := ⟨rfl, rfl⟩
  same _ _ := rfl
  few := ⟨fun | (_, none) => trivial | (_, some _) => few_of (brief.index _), fun | _, _, _, .inl _ => trivial | _, _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f model guard := by
    simp only [Argument.commits, Linking.argument, Batching.argument, argumentBy, Keyed.Late.argumentBy, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f files st name request := by
    cases request
    · simp only [Linking.argument, Batching.linking, linksBy, Keyed.Late.linkingBy, directLinks, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]; rfl
    · simp only [Linking.argument, Batching.argument, batchesBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule, Option.elim_some]
      rfl
variable {tag : Tag} {rule : HashRule} {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
theorem carries (brief : Brief X (part := part) rule first each) : (lazily Fits provider key tag brief turns).Carries (withTags Tag R).withLinks R.withLinks (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ _ => rfl, fun all served x serves => ?_, fun _ _ serves => serves.1⟩
  obtain ⟨_, request⟩ := x
  simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
  exact serves
def simulates (brief : Brief X (part := part) plainly first each) (S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit) :
    (lazily Fits provider key tag brief turns).Simulates R.withLinks S.linked (simulator X part Fits provider key S).linked where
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
theorem real_same (rule rule') {h} (e : rule.on h = rule'.on h) (model guard V Z) :
    (realExp (linkedBy X part Fits provider key rule').argument model guard V Z).run h = (realExp (linkedBy X part Fits provider key rule).argument model guard V Z).run h := by
  rw [Wraps.real_run (keys := (lateNames X part Fits provider key rule').withCommitKeys) rfl, Wraps.real_run (keys := (lateNames X part Fits provider key rule).withCommitKeys) rfl]
  let A r := (linkedBy X part Fits provider key r).argument
  have k (all : (A rule).Keys) : (fun s (x : Key × Option (BatchOf Asked)) => ((A rule').prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, Linking.argument, Batching.argument, batchesBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
theorem ideal_same (rule rule') (S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit) (model guard V Z) :
    idealExp R.withLinks (linkedBy X part Fits provider key rule).argument (simulator X part Fits provider key S).linked model guard V Z =
      idealExp R.withLinks (linkedBy X part Fits provider key rule').argument (simulator X part Fits provider key S).linked model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  refine congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ ⟨_, x⟩ => ?_)))
  cases x <;> simp only [Linking.Simulator.linked, Relation.withLinks, Option.map] <;> rfl
theorem pasted_step {h made mode} (k : X.Honest h made mode) {files : (Sealed × Bytes) × Sealed × Bytes} {batch link} {π : Shared × List Own}
    (yes : batchStep h (checkLink (part := part)) (fun m g r => Keyed.checkRequest modes part Fits (place (mode, made.tag)) r.score m g r.request) files.1.1 files.2.1 (some batch) (.inr (link, π)) = true) :
    batchStep h (checkLink (part := part)) (check X part Fits mode (made.tag, made.sealed)) files.1.1 files.2.1 (some batch) (.inr (link, (pasted X part mode made (heads files link).1 (heads files link).2 π.1).evaluate h, π.2)) = true :=
  let ⟨a, b⟩ := batchStep_iff.1 yes
  batchStep_iff.2 ⟨a, allMarked_mono (fun _ _ y => isSome_unit.2 (check_iff.2 ⟨k.taken, (congrArg (Check.at _ <| Indexed.checkRequest _ _ _ _ _ _ _ _ _ ·) (pasted_eq ..)).symm.trans (pasted_passes k (isSome_unit.1 y))⟩)) _ _ b⟩
theorem brief_of {first each} (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any) :
    Brief X (part := part) plainly first each ∧ Brief X (part := part) endRule (first * 2 ^ 41) (each * 2 ^ 41) :=
  have k mode made model safeguard shared : FewAlg (pasted X part mode made model safeguard shared) each Any := FewAlg.bind (short.2 ..) (fun _ _ => trivial) le_rfl
  ⟨⟨fun _ => (plainly_eq _).symm ▸ short.1 _, fun _ _ _ _ _ => (plainly_eq _).symm ▸ k ..⟩, fun _ => few_ruled rule_few (short.1 _), fun _ _ _ _ _ => few_ruled rule_few (k ..)⟩
end Proof
open KL.Keyed.InBatches.Late.Proof
variable {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit} (tag : Tag)
  (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any)
include tag short
theorem serves (honest : ∀ h mode, X.Honest h ((X.make mode).evaluate h) mode) {α} (below : Completeness (withTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) α) :
    Completeness R.withLinks (linkedBy X part Fits provider key endRule).argument (renewing links N turns) α := by
  have brief := (Late.Proof.brief_of short).2
  refine (lazily Fits provider key tag brief turns).completeness (Late.Proof.carries brief) below (fun f model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, Batching.argument, argumentBy, Keyed.Late.argumentBy, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (run_linked (tag, []) ..)).2 ?_
  replace yes := (passes_iff (run_direct ..)).1 yes
  have k := honest (endRule.on f) (key name); rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : DeterministicOracleAlgorithm α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some batch, .inr (link, π), yes =>
    have e := eval (pasted X part (key name) ((X.make (key name)).underRule endRule |>.evaluate f) (heads files link).1 (heads files link).2 π.1) fun shared => (Sum.inr (link, ((((X.make (key name)).underRule endRule |>.evaluate f).tag, ((X.make (key name)).underRule endRule |>.evaluate f).sealed), shared), π.2) : Link ⊕ _)
    exact (congrArg (fun z => batchStep (endRule.on f) (checkLink (part := part)) (check X part Fits (key name) (split (tag, []) z).1) files.1.1 files.2.1 (some batch) (split (tag, []) z).2) e).trans (pasted_step k yes)
attribute [local irreducible] endRule realExp idealExp in
theorem hides {S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit} {ζ} (below : ZeroKnowledge (withTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R.withLinks (linkedBy X part Fits provider key endRule).argument (renewing links N turns) (simulator X part Fits provider key S).linked fun queries => ζ (queries + turns * (each + first)) + 1 / 2 ^ 250 := by
  have brief := (Late.Proof.brief_of short).1
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (lazily Fits provider key tag brief turns).zeroKnowledge (Late.Proof.carries brief) (Late.Proof.simulates brief S) below model guard t V Z fair bound
  rw [Late.Proof.ideal_same endRule plainly]
  exact ⟨near_ruled (fun h e => Late.Proof.real_same plainly endRule e.symm model guard V Z) near, once⟩
end

/-! ## Under the commit keys -/

variable {Y : Outer (Indexed.paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
  {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞} {takes : (Bool → Paths.Indexed Tag) → Check Unit}
open KL.Keyed.InBatches.Late.Proof
variable (Y part Fits provider key) in
abbrev atop := (late Y part Fits provider key).inBatches (batchesBy Y.inner part Fits (serving Y part provider) key endRule)
variable (Y part Fits provider key model safeguard) in
abbrev found : Extractor (batchesBy Y.inner part Fits (serving Y part provider) key endRule).argument := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
namespace Proof
theorem run_atop (seal') (f : Hash) (keys vk) (model safeguard : Sealed) : ∀ batch π, ((atop Y part Fits provider key).linking.argument.verify (keys, vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (fun m g l => checkLinks part (keys.1.2, keys.2.2) m g l.1 l.2) (check Y.inner part Fits vk (split seal' π).1) model safeguard batch (split seal' π).2)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
theorem check_held (has : modes.safeguard = some part) (D) {X : Sealing (Indexed.paired modes place)} {h mode seal' m g r π} (y : Check.at h (check (modes := held modes D) (X.held D) (Direct.part (D true) part) Fits mode seal' m g r π) = some ()) :
    Check.at h (check X part Fits mode seal' m g r π) = some () := let ⟨s, t⟩ := check_iff.1 y; check_iff.2 ⟨s, request_held has D t⟩
variable (Y part Fits provider key) in
def atopKeys (made : Bool → Paths.Indexed Tag) := ((atop Y part Fits provider key).keys (lateNames Y.inner part Fits (serving Y part provider) key endRule) (Y.keys made)).withCommitKeys
theorem index_atop : (atop Y part Fits provider key).linking.argument.index = (Indexed.reading endRule Y.make).bind fun made => .pure (some (atopKeys Y part Fits provider key made)) := by
  simp only [Linking.argument, CommitKeys.argument, CommitKeys.inBatches, Batching.argument, argumentBy, late, Once.late, reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
end Proof
variable (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ()) (tag : Tag)
section
variable (after : AnyFiles.After (logged (Y.make.underRule endRule)) (Y.Wrong takes part model safeguard Valid IsVerdict) ε)
include after honest
theorem members : let O := atop Y part Fits provider key; let A := O.linking.argument; let E := O.linking.extractor (O.extractor (found Y part Fits provider key model safeguard))
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine cheats_of index_atop (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (After.seeing after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c _ (x : Bytes) => .inl (c.2.2.1, some (c.1.2 ++ x), none))
    exact ⟨⟨by rw [e]; exact (honest _).2, Once.Proof.loneFile (isSome_unit.1 yes), rfl⟩, fun k => (Option.isSome_iff_ne_none.1 (k.1 rfl)) no⟩
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (After.seeing after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c _ (x : Bytes) => .inl (c.2.2.1, none, some (c.2.1.2 ++ x)))
    exact ⟨⟨by rw [e]; exact (honest _).2, rfl, Once.Proof.loneFile (isSome_unit.1 yes)⟩, fun k => (Option.isSome_iff_ne_none.1 (k.2 rfl)) no⟩
include has tag
/-- **Soundness for all marked clients at once**, at the error of one. -/
theorem sound : let O := atop Y part Fits provider key
    Soundness (batchRelation key Valid IsVerdict Admits).withLinks O.linking.argument (O.linking.extractor (O.extractor (found Y part Fits provider key model safeguard))) fun a b => ε (a + b) := by
  refine cheats_of index_atop (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_atop (tag, []) ..)) fun a b St committer prover few few' => ?_
  let R := relation key Valid IsVerdict Admits
  let sent := fun (c : Sealed × Sealed × (Bool → Paths.Indexed Tag) × St) (log : QueryLog) (x : Key × (Bytes × Bytes) × Option (BatchOf Asked) × (Link ⊕ (Option Link × ((Tag × Bytes) × Shared) × List Own))) =>
    if bad : ∃ y : Option Link × ((Tag × Bytes) × Shared) × Asked × Own, (∃ batch ∈ x.2.2.1, ∃ parts, x.2.2.2 = .inr (y.1, y.2.1, parts) ∧ ∃ i : ℕ, (∃ m ∈ batch.marked[i]?, m.1 = y.2.2.1) ∧ parts[i]? = some y.2.2.2) ∧
        ¬∃ w ∈ model c.1.1 log, ∃ s ∈ safeguard c.2.1.1 log, R.holds x.1 w s y.2.2.1 then let y := bad.choose; let proof := proofFor y.2.1.2 y.2.2.2
      Sum.inr (y.2.2.1.score :: y.2.2.1.words, y.2.2.1.reply, (((key x.1, y.2.1.1.1), Y.pack (key x.1) y.2.1.1.2 c.2.2.1, whole (c.1, x.2.1.1) (c.2.1, x.2.1.2) proof, linkFiles y.1) : Y.Proof), proof.evidence)
    else Sum.inl (c.2.2.1, some (c.1.2 ++ x.2.1.1), some (c.2.1.2 ++ x.2.1.2))
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (After.seeing after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) sent)
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨rfl, yes, wrong⟩
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, ∀ m ∈ BatchOf.marked r, R.holds name w s m.1 at wrong
  simp only [Set.mem_ofPred_eq, sent]
  split <;> rename_i bad
  · obtain ⟨⟨batch, rfl, parts, e', i, ⟨m, sits, is⟩, own⟩, no⟩ := bad.choose_spec
    generalize bad.choose = y at *
    obtain ⟨link, ⟨⟨t, sealed⟩, shared⟩, asked, mine⟩ := y
    obtain rfl : proof = _ := e'
    obtain ⟨linked, last⟩ := batchStep_iff.1 last
    obtain ⟨_, o, last⟩ := allMarked_mem last i m sits
    obtain rfl := Option.some.inj (own.symm.trans o); subst is
    obtain ⟨taken, last⟩ := check_iff.1 (isSome_unit.1 last)
    exact wrong_of (key := fun name => (key name, m.1.score)) (Admits := Admits) (takes := takes) (r := m.1.request) has ((honest _).1.own (_, _) _ taken) taken ⟨isSome_unit.1 once, isSome_unit.1 once'⟩ linked last no
  · refine ⟨⟨(honest _).2, Once.Proof.loneFile (isSome_unit.1 once), Once.Proof.loneFile (isSome_unit.1 once')⟩, fun ⟨a, b⟩ => wrong ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), ?_⟩⟩
    rintro batch rfl m mem
    obtain _ | ⟨link, shared, parts⟩ := proof; · cases last
    obtain ⟨i, sits⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨own, o, -⟩ := allMarked_mem (batchStep_iff.1 last).2 i m sits
    by_contra no
    refine bad ⟨(link, shared, m.1, own), ⟨batch, rfl, parts, rfl, i, ⟨m, sits, rfl⟩, o⟩, fun ⟨w, u, s, v, k⟩ => no ?_⟩
    rwa [Option.get_of_mem _ u, Option.get_of_mem _ v]
end
variable {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
include has honest tag in
theorem complete (short : ∀ x, (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h mode, Y.inner.Honest h ((Y.inner.make mode).evaluate h) mode) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (withTags Tag R).withLinks (heldLinked Y part Fits provider key place x).argument (renewing links N turns) 0) :
    Completeness R.withLinks (atop Y part Fits provider key).linking.argument (renewing links N turns) 0 := by
  let named := lateNames Y.inner part Fits (serving Y part provider) key endRule
  refine CommitKeys.completeness (O := atop Y part Fits provider key) (fun f => ⟨named, rfl⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Keyed.Proof.Serving.opening (Fits := Fits) (key := fun name : Key × Tag => (tagged place key name, 0)) (opens (Y := Y) opened) w s)) fun f names' e => ?_
  · rw [open_run (keys := named.withCommitKeys) rfl, open_run (keys := (Keyed.Proof.Sound.keys ..).withCommitKeys) rfl]
    simp only [Argument.opens, Linking.argument, Batching.argument, argumentBy, Keyed.Late.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (pure_inj (a := some named) e)
  let h := endRule.on f; let x := Y.make.evaluate h; let D := Y.direct x
  refine ⟨(linkedBy (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key endRule).argument, ⟨fun s => .done (named.withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (lateNames (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key endRule).withCommitKeys, ⟨rfl, rfl, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    serves (modes := held modes D) (X := Y.inner.held D) tag (short x) (fun h mode => (indexed h mode).held D) (below x), fun p => ?_⟩
  · simp only [Argument.commits, Linking.argument, Batching.argument, argumentBy, Keyed.Late.argumentBy, Keyed.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, Batching.linking, linksBy, Keyed.Late.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, CommitAndProve.run_bind, (kept_steps f x st.2.2).2, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)
    · have same mode made m g sh : (pasted (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) mode made m g sh).evaluate h = (pasted Y.inner part mode made m g sh).evaluate h := by
        simp only [pasted, through_evaluate_bind, pasted_held has]
      simp only [Linking.argument, Batching.argument, batchesBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading]
      erw [kept_batch f x st.2.2, PMF.bind_map]; simp only [h] at same; simp only [same]; rfl
  intro q _ keys a b
  have k : keys = Y.keys x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨(congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct (honest h).1.model (CommitKeys.decides_iff.1 a)),
    (congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct ((honest h).1.safeguard _ has) (CommitKeys.decides_iff.1 b))⟩, fun name request π yes => (passes_iff (run_atop (tag, []) ..)).2 ?_⟩
  replace yes := (passes_iff (run_linked (tag, []) ..)).1 yes
  have e m g l : checkLink (modes := held modes D) (part := Direct.part (D true) part) m g l = checkLinks part (Y.keys x) m g l.1 l.2 :=
    congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a (m.1, l.1.1) l.2.1 >>= fun _ => b (g.1, l.1.2) l.2.2) (linked_of_direct (honest h).1.model modes.modelLink) (linked_of_direct ((honest h).1.safeguard _ has) modes.safeguardLink)
  match request, π, yes with
  | none, .inl _, yes => exact (congrArg (fun c => (Check.at h c).isSome) (e ..)).symm.trans yes
  | some _, .inr _, yes =>
    obtain ⟨u, v⟩ := batchStep_iff.1 yes
    exact batchStep_iff.2 ⟨fun l m => (congrArg (Check.at h) (e ..)).symm.trans (u l m), allMarked_mono (fun _ _ y => isSome_unit.2 (check_held has D (isSome_unit.1 y))) _ _ v⟩
variable {n m : ℕ} {β : ℕ → ℝ≥0∞} (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
  (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (Once.pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
include has honest once pastes tag in
/-- **All four.** -/
theorem secure (few : N ≤ turns) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (withTags Tag (batchRelation key Valid IsVerdict Admits)).withLinks (heldLinked Y part Fits provider key place x).argument (renewing links N turns) 0)
    (opens : let A := Keyed.argument modes part Fits (serving Y part provider) fun name => (tagged place key name, 0); let E := Keyed.extractor _ _ _ _ _ model safeguard
      CheatsAtMost A E (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) (fun a b => β (a + b)) ∧
      CheatsAtMost A E (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b))
    {inner ζ ζ'} (hidden : ZeroKnowledge (withTags Tag (batchRelation key Valid IsVerdict Admits)).withLinks (directLinked modes part Fits (serving Y part provider) (tagged place key)).argument (renewing links N turns)
      (directSimulator modes part Fits (serving Y part provider) (tagged place key) inner turns).linked ζ)
    (short : (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (short' : ∀ x mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h mode, Y.inner.Honest h ((Y.inner.make mode).evaluate h) mode) (within : ∀ q, β (q + n) ≤ ε q)
    (after : AnyFiles.After (logged Y.make) (Y.Wrong takes part model safeguard Valid IsVerdict) ε) (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * (n + m)) + turns * (each + first)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') :
    (batched Y part Fits provider key model safeguard inner turns).named.Secure (batchRelation key Valid IsVerdict Admits) N links turns 0
      (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  rw [batched, CommitKeys.batched_named]
  let O := atop Y part Fits provider key
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
    FewAlg.bind once.1 (fun x _ => ⟨fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
  have ruled : O.index.underRule endRule = O.index := (ruled_bind ..).trans (by rw [once.2]; rfl)
  rw [← once.2] at after
  let named := lateNames Y.inner part Fits (serving Y part provider) key endRule
  exact CommitKeys.secure (O := O) (fun _ => ⟨named, rfl⟩) brief ruled few (complete has honest tag (fun x => ⟨short.1, short' x⟩) indexed opened below) (sound has honest tag after) (members honest after)
    ⟨fun a b St c p x => opens.1 a b St (fun _ => c named.withCommitKeys) p fun _ => x _, fun a b St c p x => opens.2 a b St (fun _ => c named.withCommitKeys) p fun _ => x _⟩ within (hides tag short hidden) small
omit has honest once pastes tag
/-- **The simulator reads marked requests alone.** -/
theorem blind {inner} : (batched Y part Fits provider key model safeguard inner turns).simulator.toSimulator.ReadsOnly BatchOf.marked := by
  rintro ⟨heads, state, log, turn⟩ name x x' _ e
  simp only [batched, CommitKeys.batched, CommitKeys.simulator, simulator, directSimulator, e]
/-- **No two unlike requests pass at one place of one shared part**, on the first copies and on a link. -/
theorem places {inner} {first n : ℕ} (slotted : ∀ mode, Slotted (modes.at (place mode))) (short : FewAlg Y.make first Any) (few : ∀ mode sealed cs files kept, Few ((Y.inner.key mode sealed).batch cs files kept) n Any) (small : first ≤ 2 ^ 53 + 2 ^ 50 ∧ n ≤ 2 ^ 50) :
    let X := (batched Y part Fits provider key model safeguard inner turns).byKey; let ε a b := Final.indexedError (a + b)
    X.batching.SameAtEachPlace X.extractor Asked.Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same ε := by
  intro X ε
  have le a b : collisionError (a + b + (first + (4 + n + 2 ^ 40))) + 1 / 2 ^ 250 ≤ Final.indexedError (a + b) :=
    (add_le_add (collision_mono (by obtain ⟨x, y⟩ := small; generalize a + b = q; omega)) le_rfl).trans (Final.Keyed.Proof.opensWithin (first := 2 ^ 54) le_rfl (a + b))
  let says' h (cm cm' : Sealed) name (shared : (Tag × Bytes) × Shared) (one : Asked × Own) := (Check.at (endRule.on h) (check Y.inner part Fits (key name) shared.1 cm cm' one.1 (proofFor shared.2 one.2))).isSome
  let keys made := (late Y part Fits provider key).keys (lateNames Y.inner part Fits (serving Y part provider) key endRule) (Y.keys made)
  have index : X.argument.index = (Indexed.reading endRule Y.make).bind fun made => .pure (some (keys made)) := by
    simp only [X, Batched.byKey, batched, CommitKeys.batched, CommitKeys.argument, argumentBy, late, Once.late, reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
  have both {f : Hash} {a b : Check Unit} : ((decides a).bind fun u => (decides b).bind fun v => .pure (u && v)).run f = .pure ((Check.at (endRule.on f) a).isSome && (Check.at (endRule.on f) b).isSome) := linked_run (run_decides ..)
  constructor
  · refine cheats_of (A := X.argument) index (tells := fun h _ cm cm' x => says' h cm cm' x.1 x.2.1 x.2.2.1 && says' h cm cm' x.1 x.2.1 x.2.2.2) (fun _ _ _ _ _ => both) fun a b St committer prover u v => ?_
    refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) ((rareAfter short u (fun c => v c.2.2)
      (fun c (x : Key × ((Tag × Bytes) × Shared) × (Asked × Own) × Asked × Own) => pairCheck _ (sharedCheck part Y.inner (key x.1, x.2.1.1.1) x.2.1.1.2 c.1 c.2.1 x.2.1.2) x.2.2.1 x.2.2.2) (fun _ _ => few_pair (slotted _) (few_shared few ..) ..)
      (fun x => placeOf x.2.2.1.2 = placeOf x.2.2.2.2 ∧ ¬x.2.2.1.1.Same x.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _) good run logged bad.1)).trans (le a b))
    rintro z ⟨-, yes, bad⟩
    replace yes := (Bool.and_eq_true ..).mp yes
    exact ⟨passes_pair (check_iff.1 (isSome_unit.1 yes.1)).2 (check_iff.1 (isSome_unit.1 yes.2)).2, bad⟩
  · refine cheats_of (A := X.argument) index (tells := fun h _ cm cm' (z : (Bytes × Bytes) × _) => says' h (cm.1, z.1.1) (cm'.1, z.1.2) z.2.1 z.2.2.1 z.2.2.2.1 && says' h (cm.1, z.1.1) (cm'.1, z.1.2) z.2.1 z.2.2.1 z.2.2.2.2) (fun _ _ _ _ _ => both) fun a b St committer prover u v => ?_
    refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) ((rareAfter short u (fun c => v c.2.2)
      (fun c (z : (Bytes × Bytes) × Key × ((Tag × Bytes) × Shared) × (Asked × Own) × Asked × Own) => let x := z.2; pairCheck _ (sharedCheck part Y.inner (key x.1, x.2.1.1.1) x.2.1.1.2 (c.1.1, z.1.1) (c.2.1.1, z.1.2) x.2.1.2) x.2.2.1 x.2.2.2) (fun _ _ => few_pair (slotted _) (few_shared few ..) ..)
      (fun z => let x := z.2; placeOf x.2.2.1.2 = placeOf x.2.2.2.2 ∧ ¬x.2.2.1.1.Same x.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _) good run logged bad.1)).trans (le a b))
    rintro z ⟨-, yes, bad⟩
    replace yes := (Bool.and_eq_true ..).mp yes
    exact ⟨passes_pair (check_iff.1 (isSome_unit.1 yes.1)).2 (check_iff.1 (isSome_unit.1 yes.2)).2, bad⟩
end KL.Keyed.InBatches.Late
