-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootWrap.lean: completeness and zero knowledge of kits under a root with an indexer, from those of the argument whose keys name tags. After KL/KeyedKitsWrap. -/
import KL.KeyedRootSystem
import KL.KeyedKitsWrap
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
variable {K : Kits} {T : K.Root} {X : K.Seals} {provider : T.Provider} {Key : Type} {key : Key → X.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag)}
open Seals (Heads onLink)
open Seals.Proof (lastStep Brief)
namespace Proof
variable (X provider key index) in
def keys (rule) (made : Key → Paths.Indexed X.Tag) : (sealedBy provider X key index rule).Keys := (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed))
theorem run_verify (hash : Hash) (vk) (model safeguard : Told K) : ∀ request proof,
    ((sealedLinking provider X key index).argument.verify (((), ()), vk) model safeguard request proof).run hash = PMF.pure (lastStep X (endRule.on hash) vk model.2 safeguard.2 request proof)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ => rfl
  | some _, .inl _ => rfl
theorem verify_below {Key : Type} {key : Key → K.Place × ℕ} (vk) (model safeguard : Told K) : ∀ request proof,
    (linking provider key).argument.verify vk model safeguard request proof = (Kits.linking provider.kits key).argument.verify vk model.2 safeguard.2 request proof
  | none, .inl _ | none, .inr _ | some _, .inl _ | some _, .inr (none, _) | some _, .inr (some _, _) => rfl
def heads (files : (Told K × Shown K) × Told K × Shown K) (link : Option (Kits.Proof.Links K)) : Heads K := link.elim (files.1.1.2, files.2.1.2) fun l => onLink (files.1.1.2, files.2.1.2) l.1
variable (provider key) in
def wraps {rule first each} (brief : Brief X index rule first each) (turns : ℕ) : Wraps (linking provider (X.names key)).argument (sealedLinkingBy provider X key index rule).argument where
  Held := Key → Paths.Indexed X.Tag
  names := Argument.Keys.withCommitKeys (A := argument provider (X.names key)) (((), ()), fun name => (X.names key name, X.names key name))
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
    simp only [Argument.commits, Linking.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [Linking.argument, sealedLinkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      obtain ⟨_ | _, _⟩ := st <;> rfl
    · simp only [Linking.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns links N : ℕ} (brief : Brief X index rule first each) {R : Relation (Key × X.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit}
theorem carries (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) :
    (wraps provider key brief turns).Carries R.withLinks R'.withLinks (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun all name w s r right r' m => (congrFun₃ (same ..).1 ..).mpr (right r' m), fun all name r taken r' m => (congrFun (same ..).2 _).mpr (taken r' m), fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index plainly first each) (S : (linking provider (X.names key)).Simulator Unit) :
    (wraps provider key brief turns).Simulates S.linked (sealedSimulator provider X key index S).linked where
  state made files st := (st.1, made, heads files st.1, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := S.linked.answer) (none, ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [Linking.Simulator.linked, sealedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [Linking.Simulator.linked, sealedSimulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : DeterministicOracleAlgorithm Keyed.Proof) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) (fun proof => (.inr (st.1, proof) : Kits.Proof.Links K ⊕ (Option (Kits.Proof.Links K) × Keyed.Proof))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [Linking.Simulator.linked, sealedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 obtain ⟨_ | _, _⟩ := st <;> rfl
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Brief X index rule first each) {first' each'} (brief' : Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (sealedLinking provider X key index).argument model guard V Z).run h = (realExp (sealedLinkingBy provider X key index rule).argument model guard V Z).run h := by
  have v : (wraps provider key brief' 0).index.evaluate h = (wraps provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps provider key brief' 0) h), v]
  let A r := (sealedLinkingBy provider X key index r).argument
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, Linking.argument, sealedBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
end Proof
variable {first each turns links N : ℕ} {R : Relation (Key × X.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
local notation "B" => Linking.argument (linking provider (X.names key))
include same short
theorem completeness (honest : ∀ h name, (X.sealing (key name).1.1).Honest h (index.evaluate h name) (key name).1.2) {α} (below : Completeness R.withLinks B (renewing links N turns) α) :
    Completeness R'.withLinks (sealedLinking provider X key index).argument (renewing links N turns) α := by
  have brief : Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (Proof.wraps provider key brief turns).completeness (Proof.carries brief same) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, Linking.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  refine fun yes => (passes_iff (Proof.run_verify ..)).2 ?_
  replace yes := (passes_iff ((congrArg (OracleAlgorithm.run f) (Proof.verify_below ..)).trans (Kits.Proof.run_verify ..))).1 yes
  have k := honest (endRule.on f) name; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : DeterministicOracleAlgorithm α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (none, _), yes => exact (congrArg (lastStep X _ _ _ _ _) (eval ..)).trans (isSome_unit.2 (pasted_passes k (isSome_unit.1 yes)))
  | some _, .inr (some _, _), yes =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
    exact (congrArg (lastStep X _ _ _ _ _) (eval ..)).trans (Bool.and_eq_true_iff.2 ⟨a, isSome_unit.2 (pasted_passes k (isSome_unit.1 b))⟩)
theorem zeroKnowledge {S : (linking provider (X.names key)).Simulator Unit} {ζ} (below : ZeroKnowledge R.withLinks B (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R'.withLinks (sealedLinking provider X key index).argument (renewing links N turns) (sealedSimulator provider X key index S).linked fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  obtain ⟨near, once⟩ := (Proof.wraps provider key brief turns).zeroKnowledge (Proof.carries brief same) (Proof.simulates brief S) below model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (sealedLinking provider X key index).argument (sealedSimulator provider X key index S).linked model guard V Z =
      idealExp R'.withLinks (sealedLinkingBy provider X key index plainly).argument (sealedSimulator provider X key index S).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := Proof.real_same (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end KL.Keyed.Kits.Root
