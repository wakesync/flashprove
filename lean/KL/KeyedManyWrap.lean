-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManyWrap.lean: the steps of KL/KeyedManySystem with an indexer that commits to the index of each room. After KL/KeyedKitsIndexed and KL/KeyedKitsWrap. -/
import KL.KeyedManyServes
import KL.KeyedKitsWrap
noncomputable section
namespace KL.Keyed.Many
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {K : Kits} {Key : Type} {provider : Provider K} {key : Key → K.Place × ℕ} {Valid : K.Place → K.Model → List Token → List Token → Prop}
  {IsVerdict : K.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : K.Place → List ClientRequest → Prop}
/-- Many.zeroKnowledge, up to any number of queries. -/
theorem zeroKnowledgeTo (starts : Starts provider) {budget : LinkBudget} {turns most} {admits : K.Model → K.Safeguards → K.Place → List ClientRequest → Prop} (few : turns ≤ most)
    (takes : ∀ w s, Takes key Valid Admits (admits w s) w) {inner : Inner K} {tells : K.Model → K.Safeguards → VerifiableInference.Batch K.Place → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ w s name request, (relation key Valid IsVerdict Admits).holds name w s request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells w s ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ w s, ZeroKnowledgeBy inner ((running provider budget w s).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (tells w s))) (Limits.withLinks ⟨admits w s, turns, most, most⟩) error) :
    ZeroKnowledge (relation key Valid IsVerdict Admits).withLinks (linking provider key).argument (renewing budget.links budget.batches turns) (simulator provider key inner turns).linked fun queries => if queries ≤ most then error else 1 := by
  intro w s t V Z fair bound
  refine ⟨?_, Hides.consistent V Z⟩
  by_cases le : t ≤ most
  · exact (Hides.near V Z fair starts (takes w s) (told w s) few le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end KL.Keyed.Many
namespace KL.Keyed.Many.Seals
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
open Kits.Seals (Heads onLink)
section
variable {K : Kits} (X : K.Seals)
variable (provider : Provider K) {Key : Type} (key : Key → X.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag))
/-- Index and tree go to the prover, seal and tag to the verifier. Commitments and commit proofs are those of Many.argument. The provider also notes the heads in use. -/
def argumentBy (rule : HashRule) : Argument 256 Key K.Model K.Safeguards Request := let A := Many.argument provider (X.names key)
  { A with
    ProverKey := (X.Place × ℕ) × Paths.Indexed X.Tag
    VerifierKey := (X.Place × ℕ) × X.Tag × Bytes
    ModelState := (K.Kit → Sealed) × A.ModelState
    State := Heads K × A.State
    index := (Indexed.reading rule index).bind fun made => .pure (some (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)))
    commitModel := fun _ model => (A.commitModel () model).bind fun out => .pure (out.1, out.2.1, out.1, out.2.2)
    commitSafeguards := fun _ st safeguards => (A.commitSafeguards () st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, out.1), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => (A.prove (⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩, pk.1.2) st.2 request).bind fun out =>
      (Indexed.reading rule (X.pasted pk.1.1 pk.2 st.1 out.1)).bind fun proof => .pure (proof, st.1, out.2)
    verify := fun vk model safeguard request proof => decides (X.checkAt vk model safeguard request proof) }
/-- Links are those of Many.linking. They read no index. -/
def linkingBy (rule : HashRule) : Linking (argumentBy X provider key index rule) := let L := Many.linking provider (X.names key)
  { Link := K.Kit → Bytes × Bytes
    LinkProof := K.Kit → Bytes × Bytes
    renew := fun _ st => (L.renew ((), ()) st.2).bind fun out => .pure (out.1, out.2.1, onLink st.1 out.1, out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link request proof => let now := onLink (model, safeguard) link; decides (X.checkAt vk now.1 now.2 request proof) }
/-- **The argument and its links.** All honest steps read the hash function through the rule that ends a search for work. -/
abbrev argument := argumentBy X provider key index endRule
abbrev linking := linkingBy X provider key index endRule
/-- It reads the digests, and the queries of indexer and committer. -/
def extractor (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) :
    CommitAndProve.Preprocessing.Extractor (argument X provider key index) := ⟨fun _ sealed => model (sealed 0).1, fun _ sealed => safeguards fun master => (sealed (K.keeper master)).1⟩
open CommitAndProve.Preprocessing.Wrap (on) in
/-- **The simulator** runs that of Many.argument, and runs indexer and pasting on its answers. -/
def simulator {rule} (S : (Many.linking provider (X.names key)).Simulator Unit) : (linkingBy X provider key index rule).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (on S.answer (X.pasted (key name).1 (made name) heads out.1) out.2).map fun (proof, _, st) => (proof, made, heads, st)
  renew := fun (made, heads, st) => (S.renew st).map fun out => (out.1, made, onLink heads out.1.1, out.2)
end
variable {K : Kits} {X : K.Seals} {provider : Provider K} {Key : Type} {key : Key → X.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag)}
namespace Proof
variable (X provider key index) in
def keys (rule) (made : Key → Paths.Indexed X.Tag) : (argumentBy X provider key index rule).Keys := (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed))
open Kits.Seals.Proof (lastStep heads Brief)
theorem run_verify (hash : Hash) (vk) (model safeguard : K.Kit → Sealed) : ∀ request proof,
    ((linking X provider key index).argument.verify (((), ()), vk) model safeguard request proof).run hash = PMF.pure (lastStep X (endRule.on hash) vk model safeguard request proof)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ => rfl
  | some _, .inl _ => rfl
variable (provider key) in
def wraps {rule first each} (brief : Brief X index rule first each) (turns : ℕ) : Wraps (Many.linking provider (X.names key)).argument (linkingBy X provider key index rule).argument where
  Held := Key → Paths.Indexed X.Tag
  names := Hides.keys provider _
  index := index.underRule rule
  keys made := (keys X provider key index rule made).withCommitKeys
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, proof) => let pk := (start.1.2 x.1).1.2
      ((X.pasted pk.1.1 pk.2 (heads start.2 link) proof).underRule rule).bind fun proof => .done (.inr (link, proof))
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
      obtain ⟨_ | _, _⟩ := st <;> rfl
    · simp only [Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns links N : ℕ} (brief : Brief X index rule first each) {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
theorem carries (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) :
    (wraps provider key brief turns).Carries R.withLinks R'.withLinks (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun all name w s r right r' m => (congrFun₃ (same ..).1 ..).mpr (right r' m), fun all name r taken r' m => (congrFun (same ..).2 _).mpr (taken r' m), fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index plainly first each) (S : (Many.linking provider (X.names key)).Simulator Unit) :
    (wraps provider key brief turns).Simulates S.linked (simulator X provider key index S).linked where
  state made files st := (st.1, made, heads files st.1, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := S.linked.answer) (none, ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [Linking.Simulator.linked, simulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [Linking.Simulator.linked, simulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : DeterministicOracleAlgorithm Keyed.Proof) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) (fun proof => (.inr (st.1, proof) : Kits.Proof.Links K ⊕ (Option (Kits.Proof.Links K) × Keyed.Proof))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [Linking.Simulator.linked, simulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 obtain ⟨_ | _, _⟩ := st <;> rfl
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Brief X index rule first each) {first' each'} (brief' : Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (linking X provider key index).argument model guard V Z).run h = (realExp (linkingBy X provider key index rule).argument model guard V Z).run h := by
  have v : (wraps provider key brief' 0).index.evaluate h = (wraps provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps provider key brief' 0) h), v]
  let A r := (linkingBy X provider key index r).argument
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, Linking.argument, argumentBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
end Proof
theorem run_plain {Key : Type} {key : Key → K.Place × ℕ} (hash : Hash) (named : K.Place × ℕ) (model safeguard : K.Kit → Keyed.Sealed) (request proof) :
    ((Many.linking provider key).argument.verify (((), ()), named) model safeguard request proof).run hash = PMF.pure (Kits.Proof.lastStep (HashRule.on endRule hash) named model safeguard request proof) := by
  have k := Kits.Proof.run_verify (provider := provider.idle) (key := key) hash named model safeguard request proof
  rcases request with _ | _ <;> rcases proof with _ | ⟨_ | _, _⟩ <;> exact k
theorem cheats {e e' ε} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} (k : CheatsAtMost (X.linking provider.idle key index).argument ((X.linking provider.idle key index).extractor (X.extractor provider.idle key index e e')) judge Wrong ε) :
    CheatsAtMost (linking X provider key index).argument ((linking X provider key index).extractor (extractor X provider key index e e')) judge Wrong ε := fun a b St c p u v => by
  have same {α : Type} (rest) : (linking X provider key index).argument.withKeysAndTrace (α := α) rest = (X.linking provider.idle key index).argument.withKeysAndTrace rest :=
    congrArg (OracleAlgorithm.bind _) (funext fun | (none, _) => rfl | (some _, _) => rfl)
  rw [same]; exact k a b St c p u v
/-- Binding and soundness speak of indexer and verifiers alone, so they are those of kits. -/
theorem bound {e e' β} (b : Binding (X.linking provider.idle key index).argument ((X.linking provider.idle key index).extractor (X.extractor provider.idle key index e e')) β) :
    Binding (linking X provider key index).argument ((linking X provider key index).extractor (extractor X provider key index e e')) β := ⟨cheats b.1, cheats b.2, cheats b.3, cheats b.4⟩
theorem sound {e e' ε} {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} (s : Soundness R (X.linking provider.idle key index).argument ((X.linking provider.idle key index).extractor (X.extractor provider.idle key index e e')) ε) :
    Soundness R (linking X provider key index).argument ((linking X provider key index).extractor (extractor X provider key index e e')) ε := by
  have same : (linking X provider key index).argument.acceptsAll = (X.linking provider.idle key index).argument.acceptsAll :=
    funext₃ fun _ _ _ => funext fun ⟨_, _, r, π⟩ => by rcases r with _ | _ <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
  unfold Soundness; rw [same]; exact cheats s
variable {first each turns links N : ℕ} {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
local notation "B" => Linking.argument (Many.linking provider (X.names key))
include same short
theorem completeness (honest : ∀ h name, (X.sealing (key name).1.1).Honest h (index.evaluate h name) (key name).1.2) {α} (below : Completeness R.withLinks B (renewing links N turns) α) :
    Completeness R'.withLinks (linking X provider key index).argument (renewing links N turns) α := by
  have brief : Kits.Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (Proof.wraps provider key brief turns).completeness (Proof.carries brief same) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (Proof.run_verify ..)).2 ?_
  replace yes := (passes_iff (run_plain ..)).1 yes
  have k := honest (endRule.on f) name; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : DeterministicOracleAlgorithm α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (none, _), yes => exact (congrArg (Kits.Seals.Proof.lastStep X _ _ _ _ _) (eval ..)).trans (isSome_unit.2 (pasted_passes k (isSome_unit.1 yes)))
  | some _, .inr (some _, _), yes =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
    exact (congrArg (Kits.Seals.Proof.lastStep X _ _ _ _ _) (eval ..)).trans (Bool.and_eq_true_iff.2 ⟨a, isSome_unit.2 (pasted_passes k (isSome_unit.1 b))⟩)
theorem zeroKnowledge {S : (Many.linking provider (X.names key)).Simulator Unit} {ζ} (below : ZeroKnowledge R.withLinks B (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R'.withLinks (linking X provider key index).argument (renewing links N turns) (simulator X provider key index S).linked fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Kits.Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Kits.Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  obtain ⟨near, once⟩ := (Proof.wraps provider key brief turns).zeroKnowledge (Proof.carries brief same) (Proof.simulates brief S) below model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (linking X provider key index).argument (simulator X provider key index S).linked model guard V Z =
      idealExp R'.withLinks (linkingBy X provider key index plainly).argument (simulator X provider key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := Proof.real_same (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end KL.Keyed.Many.Seals
