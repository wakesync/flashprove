-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsWrap.lean: completeness and zero knowledge of batches for kits, through the indexer of batches, the commit keys and the digests. After KL/KeyedGKitsWrap and KL/KeyedGOwnByKitProof. -/
import KL.ArchBatchKits
import KL.ArchBatchWrap
import KL.KeyedGOwnByKitProof
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf allMarked run_eachMarked allMarked_mono)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
open InBatches.Proof (batchStep batchStep_iff linked_run pasted_eq)
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Seals.ByKit (heads heads_link)
local notation "Det" => DeterministicOracleAlgorithm
attribute [local irreducible] endRule
variable {K : Keyed.Kits} {Key : Type}
abbrev directLinked (provider : K.Provider) (key : Key → K.Place) := ((directBatches provider key).linkingByKey (directLinks provider key)).argument fun name => (key name).1
/-- Each kit's N between its links, and the turns of all. -/
abbrev budgetOf (kit : Key → K.Kit) (turns : ℕ) (links N : K.Kit → ℕ) : Budget Key (Option (BatchOf Asked)) := byGroup kit turns fun kit => renewing (links kit) (N kit) turns
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)}
variable (X provider key index) in
abbrev sealedLinked (rule) := ((sealedBatches X provider key index rule).linkingByKey (sealedLinks X provider key index rule)).argument fun name => (key name).1
namespace Proof
theorem run_direct {Key} {key : Key → K.Place} (f : Hash) (place : K.Place) (n) (model safeguard : K.Kit → Sealed) : ∀ batch π, ((directLinked provider key).verify ((((), ()), place.1), place, n) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (checkLink (part := K.part place.1)) (fun m g r => Keyed.checkRequest (K.modes place.1) (K.part _) (K.Fits _) place.2 r.score m g r.request) (model place.1) (safeguard place.1) batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
theorem run_sealed (rule) (f : Hash) (vk : (X.Place × ℕ) × X.Tag × Bytes) (model safeguard : K.Kit → Sealed) : ∀ batch π, let kit := vk.1.1.1
    ((sealedLinked X provider key index rule).verify ((((), ()), kit), vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (checkLink (part := K.part kit)) (fun m g r => Indexed.checkRequest (X.sealing kit) (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 r.score m g r.request) (model kit) (safeguard kit) batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
variable (X index) in
structure Brief (rule : HashRule) (first each : ℕ) : Prop where
  index : FewAlg (index.underRule rule) first Any
  paste : ∀ place made heads shared, FewAlg ((pasted X place made heads shared).underRule rule) each Any
variable (provider key) in
def wraps {rule first each} (brief : Brief X index rule first each) (turns : ℕ) : Wraps (directLinked provider (tagged X key)) (sealedLinked X provider key index rule) where
  Held := Key → Paths.Indexed X.Tag
  names := Argument.Keys.withGroups (A := (directBatches provider (tagged X key)).argument) _ (((), ()), fun name => (zero (tagged X key) name, zero (tagged X key) name))
  index := index.underRule rule
  keys made := Argument.Keys.withGroups (A := (sealedBatches X provider key index rule).argument) _ (Seals.Proof.keys X provider (zero key) index rule made)
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, π) => let pk := (start.1.2 x.1).1.2
      ((pasted X pk.1.1 pk.2 (heads start.2 fun _ => link) π.1).underRule rule).bind fun shared => .done (.inr (link, shared, π.2))
  state _ files st := (st.1, heads files fun kit => (st.1 kit).head?, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := ⟨few_of brief.index, fun | _, _, .inl _ => trivial | _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f made model guard := by
    simp only [Argument.commits, LinkingByKey.argument, Batching.argument, sealed, Seals.argumentBy, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [LinkingByKey.argument, Batching.linkingByKey, sealedLinks, Seals.byKit, directLinks, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]
      exact congrArg₂ _ rfl (funext fun out => congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link files st.1 _ (out.1, out.2.1)))
    · simp only [LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Brief X index rule first each) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit}
theorem carries : (wraps provider key brief turns).Carries (withTags X.Tag R).withLinks R.withLinks (budgetOf (fun name => (tagged X key name).1) turns links N) (budgetOf (fun name => (key name).1) turns links N) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index plainly first each) (S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Unit) :
    (wraps provider key brief turns).Simulates (S.linked _) ((sealedSimulator X provider key index S).linked _) where
  state made files st := (st.1, made, heads files fun kit => (st.1 kit).head?, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := (S.linked fun name => (tagged X key name).1).answer) (fun _ => [], ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [LinkingByKey.Simulator.linked, sealedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [LinkingByKey.Simulator.linked, sealedSimulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : Det Shared) (own : List Own) (s l) := on_map (answer := S.answer) (answer' := (S.linked fun name => (tagged X key name).1).answer) (st.1, ·) (fun _ _ => rfl) (fun shared => (.inr (l, shared, own) : Link ⊕ (Option Link × Shared × List Own))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [LinkingByKey.Simulator.linked, sealedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 exact congrArg (PMF.map · _) (funext fun out => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (heads_link files st.1 _ out.1) rfl))))
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Brief X index rule first each) {first' each'} (brief' : Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (sealedLinked X provider key index endRule) model guard V Z).run h = (realExp (sealedLinked X provider key index rule) model guard V Z).run h := by
  have v : (wraps provider key brief' 0).index.evaluate h = (wraps provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps provider key brief' 0) h), v]
  let A r := sealedLinked X provider key index r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option (BatchOf Asked)) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
theorem ideal_same (rule rule') (S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Unit) (model guard V Z) :
    idealExp R.withLinks (sealedLinked X provider key index rule) ((sealedSimulator X provider key index S).linked _) model guard V Z =
      idealExp R.withLinks (sealedLinked X provider key index rule') ((sealedSimulator X provider key index S).linked _) model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
theorem passes_pasted (f : Hash) {name made} (honest : (X.sealing (key name).1).Honest (endRule.on f) made (key name).2) (all : Key → Paths.Indexed X.Tag) (e : all name = made) (files : ((K.Kit → Sealed) × (K.Kit → Bytes)) × (K.Kit → Sealed) × (K.Kit → Bytes)) (batch π) :
    let Yes := CommitAndProve.Preprocessing.Passes f
    Yes ((directLinked provider (tagged X key)).verify ((((), ()), (key name).1), tagged X key (name, (all name).tag), 0) files.1.1 files.2.1 batch π) →
    Yes ((sealedLinked X provider key index endRule).verify ((((), ()), (key name).1), zero key name, (all name).tag, (all name).sealed) files.1.1 files.2.1 batch ((match π with
      | .inl link => (.done (.inl link) : Det (Link ⊕ Option Link × Shared × List Own))
      | .inr (link, π) => ((pasted X (key name) (all name) (heads files fun _ => link) π.1).underRule endRule).bind fun shared => .done (.inr (link, shared, π.2))).evaluate f)) := by
  subst e
  refine fun yes => (passes_iff (run_sealed endRule f (zero key name, (all name).tag, (all name).sealed) ..)).2 ?_
  replace yes := (passes_iff (run_direct f (tagged X key (name, (all name).tag)) 0 ..)).1 yes
  have eval {α β : Type} (d : Det α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match batch, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (link, _), yes =>
    obtain ⟨a, b⟩ := batchStep_iff.1 yes
    exact (congrArg (batchStep _ _ _ _ _ _) (eval ..)).trans (batchStep_iff.2 ⟨a, allMarked_mono (fun _ _ y => isSome_unit.2 ((congrArg (Check.at _ <| Indexed.checkRequest _ _ _ _ _ _ _ _ _ ·) (pasted_eq ..)).symm.trans (pasted_passes honest (isSome_unit.1 y)))) _ _ b⟩)
theorem brief_of {first each} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any) :
    Brief X index plainly first each ∧ Brief X index endRule (first * 2 ^ 41) (each * 2 ^ 41) :=
  have k place made heads shared : FewAlg (pasted X place made heads shared) each Any := FewAlg.bind (short.2 ..) (fun _ _ => trivial) le_rfl
  ⟨⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ k ..⟩, few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (k ..)⟩
end Proof
open KL.Keyed.InBatches.Kits.Proof
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
include short
theorem sealedServes (honest : ∀ h name, (X.sealing (key name).1).Honest h (index.evaluate h name) (key name).2) {α}
    (below : Completeness (withTags X.Tag R).withLinks (directLinked provider (tagged X key)) (budgetOf (fun name => (tagged X key name).1) turns links N) α) :
    Completeness R.withLinks (sealedLinked X provider key index endRule) (budgetOf (fun name => (key name).1) turns links N) α := by
  have brief := (brief_of short).2
  refine (wraps provider key brief turns).completeness (carries brief) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, Batching.argument, sealed, Seals.argumentBy, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  exact passes_pasted f (honest _ name) ((index.underRule endRule).evaluate f) (congrFun (evaluate_underRule ..) _) files request π
attribute [local irreducible] realExp idealExp in
theorem sealedHides {S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Unit} {ζ}
    (below : ZeroKnowledge (withTags X.Tag R).withLinks (directLinked provider (tagged X key)) (budgetOf (fun name => (tagged X key name).1) turns links N) (S.linked _) ζ) :
    ZeroKnowledge R.withLinks (sealedLinked X provider key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((sealedSimulator X provider key index S).linked _)
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (wraps provider key brief turns).zeroKnowledge (carries brief) (simulates brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨InBatches.Proof.near_ruled (fun h e => real_same brief brief' e.symm model guard V Z) near, once⟩
end

/-! ## Commit keys -/

open Keyed.Kits.Outers.Proof (kept model_held safeguards_held make_eq)
open KL.Keyed.InBatches.Kits.Proof
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)} {takes}
variable (Y provider key index) in
abbrev aheadLinked := (aheadLinks Y provider key index).argument fun name => (key name).1
namespace Proof
theorem below_run (f) : (belowBatches Y provider key index).argument.index.run f = .pure (some (Seals.Proof.keys Y.seals (Y.serving provider) (zero key) index endRule (index.evaluate (endRule.on f)))) :=
  Outers.Proof.index_run (X := Y.seals) (provider := Y.serving provider) (key := zero key) f
theorem kept_batch {N : Type} (key : N → K.Place) (f x) (key' : N → (Y.held x).Place) (st pk requests) :
    ((directBatches (Y.serving provider) key).prove pk (kept x st) requests).run f = (((directBatches (Y.heldBy x (provider x)) key').prove pk st requests).run f).map (Prod.map id (kept x)) := by
  obtain ⟨⟨kit, mode⟩, c⟩ := pk
  have up (s) : (Function.update (fun j => (⟨x, st.state j⟩ : Σ x, ((provider x).service st.model st.safeguards j).State)) kit ⟨x, s⟩) = fun j => ⟨x, Function.update st.state kit s j⟩ := by
    funext j; by_cases e : j = kit
    · subst e; simp only [Function.update_self]
    · simp only [Function.update_of_ne e]
  simp only [directBatches, Keyed.Kits.Provider.behind, LinkingService.behind, Outers.heldBy, kept, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  refine Eq.trans (congrArg _ (funext fun y => Eq.trans (congrArg _ (funext fun z => Eq.trans ?_ (PMF.pure_map ..).symm)) (PMF.map_bind ..).symm)) (PMF.map_bind ..).symm
  exact congrArg (fun s => PMF.pure (_, (⟨_, _, _, s, _, _⟩ : (Y.serving provider).State))) (up _)
theorem run_ahead (f : Hash) (ck) (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : K.Kit → Sealed) : ∀ batch π, let kit := vk.1.1.1
    ((aheadLinked Y provider key index).verify ((ck, kit), vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (fun m g l => Once.checkLinks (K.part kit) ((ck.1.2 kit).1, (ck.2.2 kit).1) m g l.1 l.2)
      (fun m g r => Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 r.score m g r.request) (model kit) (safeguard kit) batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
theorem pasted_held (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {h} (x : Y.Made) (place made heads shared) : (pasted (Y.heldSeals x) place made heads shared).evaluate h = (pasted Y.seals place made heads shared).evaluate h := by
  have := Outers.Proof.pasted_held (h := h) has x place made heads (proofFor shared ([], []))
  simp only [pasted, InBatches.pasted, through_evaluate_bind]; exact congrArg (fun p : Keyed.Proof => ({ shared with batch := p.batch } : Shared)) this
theorem step_mono {h links links' check check' model safeguard} (a : ∀ l, Check.at h (links model safeguard l) = some () → Check.at h (links' model safeguard l) = some ())
    (b : ∀ m g r π, Check.at h (check m g r π) = some () → Check.at h (check' m g r π) = some ()) : ∀ {batch π}, batchStep h links check model safeguard batch π → batchStep h links' check' model safeguard batch π
  | none, .inl _, yes => isSome_unit.2 (a _ (isSome_unit.1 yes))
  | some _, .inr (_, _), yes => batchStep_iff.2 ((batchStep_iff.1 yes).imp (fun k l m => a l (k l m)) (allMarked_mono (fun _ _ y => isSome_unit.2 (b _ _ _ _ (isSome_unit.1 y))) _ _))
theorem held_step (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes) (h : Hash) {kit} (mode : Y.Mode kit × Y.Tag) (sealed) {model safeguard batch π} : let x := Y.make.evaluate h; let H := Y.held x
    batchStep h (checkLink (modes := H.modes kit) (part := H.part kit)) (fun m g r => Indexed.checkRequest (modes := H.modes kit) ((Y.heldSeals x).sealing kit) (H.part kit) (K.Fits kit) mode sealed r.score m g r.request) model safeguard batch π →
    batchStep h (fun m g l => Once.checkLinks (K.part kit) (((Y.keysOf x).1 kit).1, ((Y.keysOf x).2 kit).1) m g l.1 l.2) (fun m g r => Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) mode sealed r.score m g r.request) model safeguard batch π := by
  intro x H
  have link (m g : Sealed) (l π : Bytes × Bytes) : (checkOnce ((H.modes kit).model.via (H.modes kit).modelLink) (H.modes kit).randomString 1 (m.1, l.1) π.1 >>= fun _ => checkOnce ((H.part kit).via (H.modes kit).safeguardLink) (H.modes kit).randomString 1 (g.1, l.2) π.2) =
      Once.checkLinks (K.part kit) (((Y.keysOf x).1 kit).1, ((Y.keysOf x).2 kit).1) m g l π := by
    simp only [H, x, make_eq]
    exact congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a (m.1, l.1) π.1 >>= fun _ => b (g.1, l.2) π.2)
      (Once.Proof.linked_of_direct (honest h kit).1.model (K.modes kit).modelLink) (Once.Proof.linked_of_direct ((honest h kit).1.safeguard _ (has kit)) (K.modes kit).safeguardLink)
  exact step_mono (fun l => (congrArg (Check.at h) (link model safeguard l.1 l.2)).symm.trans) fun _ _ _ _ => Once.Proof.request_held (has _) _
end Proof
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit}
theorem aheadServes (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes) (short : FewAlg index first Any ∧ ∀ x place made heads proof, FewAlg ((Y.heldSeals x).pasted place made heads proof) each Any)
    (indexed : ∀ h name, (Y.outer (key name).1).inner.Honest h (index.evaluate h name) (key name).2)
    (opens : ∀ model guard, CommitAndProve.Pr (openExp (aheadLinked Y provider key index) model guard) (fun _ => {some false}) ≤ 0)
    (held : ∀ x, Completeness (withTags Y.Tag R).withLinks (directLinked (K := Y.held x) (Y.heldBy x (provider x)) (tagged (Y.heldSeals x) key)) (budgetOf (fun name => (tagged Y.seals key name).1) turns links N) 0) :
    Completeness R.withLinks (aheadLinked Y provider key index) (budgetOf (fun name => (key name).1) turns links N) 0 := by
  refine CommitKeys.ByKey.completeness (fun f => ⟨_, below_run f⟩) opens fun f names e => ?_
  obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (below_run f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let made := index.evaluate h; let X := Y.heldSeals x; let P := Y.heldBy x (provider x)
  refine ⟨sealedLinked (K := Y.held x) X P key index endRule, ⟨fun s => .done (Argument.Keys.withGroups (A := (belowBatches Y provider key index).argument) (fun name => (key name).1) (Seals.Proof.keys Y.seals _ (zero key) index endRule made), s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    Argument.Keys.withGroups (A := (sealedBatches (K := Y.held x) X P key index endRule).argument) (fun name => (key name).1) (Seals.Proof.keys X P (zero key) index endRule made), ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    sealedServes (K := Y.held x) (X := X) (provider := P) (key := key) ⟨short.1, short.2 x⟩ (fun h name => (indexed h name).held _) (held x), fun p => ?_⟩
  iterate 2 · simp only [LinkingByKey.argument, Batching.argument, sealed, Seals.argumentBy, CommitAndProve.run_bind, run_reading, OracleAlgorithm.run, PMF.pure_bind]; rfl
  · simp only [Argument.commits, LinkingByKey.argument, Batching.argument, sealed, Seals.argumentBy, Keyed.Kits.argument, Keyed.Kits.Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [LinkingByKey.argument, Batching.linkingByKey, sealedLinks, Seals.byKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, CommitAndProve.run_bind, Outers.ByKit.kept_link _ f x (X.names (zero key)) st.2.2, PMF.bind_bind, PMF.bind_bind, PMF.bind_map]
      simp only [PMF.bind_bind, OracleAlgorithm.run, PMF.pure_bind, Function.comp_def]
      exact congrArg _ (funext fun _ => PMF.pure_bind ..)
    · simp only [LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, X, pasted_held has]
      erw [kept_batch _ f x (tagged X key) st.2.2, PMF.bind_map]
      rfl
  intro q _ keys a b
  have k : keys = Y.keysOf x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨model_held (provider := provider) (key := zero key) (index := index) honest (CommitKeys.decides_iff.1 a), safeguards_held (provider := provider) (key := zero key) (index := index) has honest (CommitKeys.decides_iff.1 b)⟩, fun name request π yes => ?_⟩
  exact (passes_iff (run_ahead f (((), (Y.keysOf x).1), (), (Y.keysOf x).2) (zero key name, (made name).tag, (made name).sealed) ..)).2
    (held_step has honest h _ _ ((passes_iff (run_sealed (K := Y.held x) (X := X) (provider := P) (key := key) (index := index) endRule f (zero key name, (made name).tag, (made name).sealed) ..)).1 yes))
theorem aheadHides {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider (zero key) index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {inner count ζ} (hidden : ZeroKnowledge (withTags Y.Tag R).withLinks (directLinked (Y.serving provider) (tagged Y.seals key)) (budgetOf (fun name => (tagged Y.seals key name).1) turns links N) ((directSimulator _ _ inner count).linked _) ζ) :
    ZeroKnowledge R.withLinks (aheadLinked Y provider key index) (budgetOf (fun name => (key name).1) turns links N) ((aheadSimulator Y provider key index inner count).linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 :=
  CommitKeys.ByKey.zeroKnowledge (O := ahead Y provider key index) (fun f => ⟨_, below_run f⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedHides (X := Y.seals) (key := key) short hidden)
end KL.Keyed.InBatches.Kits
