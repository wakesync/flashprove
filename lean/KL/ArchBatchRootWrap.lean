-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRootWrap.lean: completeness and zero knowledge of batches under a root, through the indexer of batches, the commit keys and the pins. After KL/KeyedRootByKitWrap and KL/ArchBatchKitsWrap. -/
import KL.ArchBatchRoot
import KL.ArchBatchKitsWrap
import KL.KeyedRootKeysTree
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.InBatches.Rooted
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf allMarked run_eachMarked allMarked_mono)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
open InBatches.Proof (batchStep batchStep_iff linked_run pasted_eq)
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Seals.ByKit (heads heads_link)
open Keyed.Kits.Root (Twinned KitFiles)
open Keyed.Kits.Root.ByKit (kits)
open InBatches.Kits (budgetOf)
open InBatches.Kits.Proof (Brief brief_of)
local notation "Det" => DeterministicOracleAlgorithm
local notation "Yes" => CommitAndProve.Preprocessing.Passes
local notation "Told" => Keyed.Kits.Root.Told
attribute [local irreducible] endRule
variable {K : Keyed.Kits} {R : K.Root} {Key : Type} {T : Steps R}
abbrev directLinked (T : Steps R) (P : R.Provider) (key : Key → K.Place) := ((directBatches T P key).linkingByKey (directLinks T P key)).argument fun name => (key name).1
section
variable {X : K.Seals} {P : R.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)}
variable (T P X key index) in
abbrev sealedLinked (rule) := ((sealedBatches T P X key index rule).linkingByKey (sealedLinks T P X key index rule)).argument fun name => (key name).1
namespace Proof
theorem direct_kits {Key} {key : Key → K.Place} (vk) (model safeguard : Told K) : ∀ batch π, (directLinked T P key).verify vk model safeguard batch π = (Kits.directLinked P.kits key).verify vk model.2 safeguard.2 batch π
  | none, .inl _ | none, .inr _ | some _, .inl _ | some _, .inr (none, _) | some _, .inr (some _, _) => rfl
theorem sealed_kits (rule vk) (model safeguard : Told K) : ∀ batch π, (sealedLinked T X P key index rule).verify vk model safeguard batch π = (Kits.sealedLinked X P.kits key index rule).verify vk model.2 safeguard.2 batch π
  | none, .inl _ | none, .inr _ | some _, .inl _ | some _, .inr (none, _) | some _, .inr (some _, _) => rfl
theorem step_run (rule f pk st l) : (sealedStep T X rule pk st l).run f = ((T.prove ⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩ st.2 l).run f).bind fun out => .pure (((Kits.pasted X pk.1.1 pk.2 st.1 out.1.1).evaluate (rule.on f), out.1.2), st.1, out.2) := by
  simp only [sealedStep, CommitAndProve.run_bind, run_reading, PMF.pure_bind, OracleAlgorithm.run]
variable (T P X key index) in
def keys (rule) (made : Key → Paths.Indexed X.Tag) : (sealedBatches T P X key index rule).argument.Keys := (((), ()), fun name => ((Kits.zero key name, made name), Kits.zero key name, (made name).tag, (made name).sealed))
variable (T P key) in
def wraps {rule first each} (brief : Brief X index rule first each) (turns : ℕ) : Wraps (directLinked T P (Kits.tagged X key)) (sealedLinked T X P key index rule) where
  Held := Key → Paths.Indexed X.Tag
  names := Argument.Keys.withGroups (A := (directBatches T P (Kits.tagged X key)).argument) _ (((), ()), fun name => (Kits.zero (Kits.tagged X key) name, Kits.zero (Kits.tagged X key) name))
  index := index.underRule rule
  keys made := Argument.Keys.withGroups _ (keys T X P key index rule made)
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, π) => let pk := (start.1.2 x.1).1.2
      ((Kits.pasted X pk.1.1 pk.2 (heads (kits start.2) fun _ => link) π.1).underRule rule).bind fun shared => .done (.inr (link, shared, π.2))
  state _ files st := (st.1, heads (kits files) fun kit => (st.1 kit).head?, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := ⟨few_of brief.index, fun | _, _, .inl _ => trivial | _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f made model guard := by
    simp only [Argument.commits, LinkingByKey.argument, Batching.argument, sealed, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [LinkingByKey.argument, Batching.linkingByKey, sealedLinks, directLinks, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]
      exact congrArg₂ _ rfl (funext fun out => congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link (kits files) st.1 _ (out.1, out.2.1)))
    · simp only [LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, through_evaluate_bind, evaluate_underRule]
      erw [step_run]; simp only [PMF.bind_bind, PMF.pure_bind]; exact (PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_bind ..))
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Brief X index rule first each) {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Unit}
theorem carries : (wraps T P key brief turns).Carries (withTags X.Tag Q).withLinks Q.withLinks (budgetOf (fun name => (Kits.tagged X key name).1) turns links N) (budgetOf (fun name => (key name).1) turns links N) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index plainly first each) (S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Unit) :
    (wraps T P key brief turns).Simulates (S.linked _) ((sealedSimulator T P X key index S).linked _) where
  state made files st := (st.1, made, heads (kits files) fun kit => (st.1 kit).head?, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := (S.linked fun name => (Kits.tagged X key name).1).answer) (fun _ => [], ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [LinkingByKey.Simulator.linked, sealedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [LinkingByKey.Simulator.linked, sealedSimulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : Det Shared) (own : List Own) (s l) := on_map (answer := S.answer) (answer' := (S.linked fun name => (Kits.tagged X key name).1).answer) (st.1, ·) (fun _ _ => rfl) (fun shared => (.inr (l, shared, own) : Link ⊕ (Option Link × Shared × List Own))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [LinkingByKey.Simulator.linked, sealedSimulator, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 exact congrArg (PMF.map · _) (funext fun out => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (heads_link (kits files) st.1 _ out.1) rfl))))
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Brief X index rule first each) {first' each'} (brief' : Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (sealedLinked T X P key index endRule) model guard V Z).run h = (realExp (sealedLinked T X P key index rule) model guard V Z).run h := by
  have v : (wraps T P key brief' 0).index.evaluate h = (wraps T P key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps T P key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps T P key brief' 0) h), v]
  let A r := sealedLinked T X P key index r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option (BatchOf Asked)) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind]; erw [step_run, step_run, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
theorem ideal_same (rule rule') (S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Unit) (model guard V Z) :
    idealExp Q.withLinks (sealedLinked T X P key index rule) ((sealedSimulator T P X key index S).linked _) model guard V Z =
      idealExp Q.withLinks (sealedLinked T X P key index rule') ((sealedSimulator T P X key index S).linked _) model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
end Proof
open KL.Keyed.InBatches.Rooted.Proof
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Unit} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
include short
theorem sealedServes (honest : ∀ h name, (X.sealing (key name).1).Honest h (index.evaluate h name) (key name).2) {α}
    (below : Completeness (withTags X.Tag Q).withLinks (directLinked T P (Kits.tagged X key)) (budgetOf (fun name => (Kits.tagged X key name).1) turns links N) α) :
    Completeness Q.withLinks (sealedLinked T X P key index endRule) (budgetOf (fun name => (key name).1) turns links N) α := by
  have brief := (brief_of short).2
  refine (wraps T P key brief turns).completeness (carries brief) below (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π yes => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, Batching.argument, sealed, direct, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  have := Kits.Proof.passes_pasted (provider := P.kits) (index := index) f (honest _ name) ((index.underRule endRule).evaluate f) (congrFun (evaluate_underRule ..) _) (kits files) request π ((congrArg (Yes f) (direct_kits ..)).mp yes)
  refine (congrArg (Yes f) (sealed_kits ..)).mpr ?_
  obtain _ | ⟨_, _⟩ := π <;> exact this
attribute [local irreducible] realExp idealExp in
theorem sealedHides {S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Unit} {ζ}
    (below : ZeroKnowledge (withTags X.Tag Q).withLinks (directLinked T P (Kits.tagged X key)) (budgetOf (fun name => (Kits.tagged X key name).1) turns links N) (S.linked _) ζ) :
    ZeroKnowledge Q.withLinks (sealedLinked T X P key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((sealedSimulator T P X key index S).linked _)
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (wraps T P key brief turns).zeroKnowledge (carries brief) (simulates brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨InBatches.Proof.near_ruled (fun h e => real_same brief brief' e.symm model guard V Z) near, once⟩
end

/-! ## Commit keys -/

open Keyed.Kits.Outers.Proof (kept make_eq)
open Keyed.Kits.Root (commitKeys)
open KL.Keyed.InBatches.Rooted.Proof
variable {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)} {takes}
variable (T compare P key index) in
abbrev aheadLinked := (aheadLinks T compare P key index).argument fun name => (key name).1
variable (T compare P key index) in
abbrev ownLinked := ((ownBatches T compare P key index).linkingByKey (ownLinks T compare P key index)).argument fun name => (key name).1
namespace Proof
theorem below_run {X : K.Seals} {P : R.Provider} {key : Key → X.Place} {index} (f) : (sealedBatches T P X key index endRule).argument.index.run f = .pure (some (keys T X P key index endRule (index.evaluate (endRule.on f)))) := by
  simp only [Batching.argument, sealed, Keyed.Kits.Root.sealedBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
theorem run_ahead (f : Hash) (ck) (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : Told K) : ∀ batch π, let kit := vk.1.1.1
    ((aheadLinked T compare P key index).verify ((ck, kit), vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (fun m g l => Once.checkLinks (K.part kit) (ck.1.2.1 kit, ck.2.2 kit) m g l.1 l.2)
      (fun m g r => Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 r.score m g r.request) (model.2 kit) (safeguard.2 kit) batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
end Proof
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Unit}
set_option maxHeartbeats 800000 in
theorem aheadServes (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes) (short : FewAlg index first Any ∧ ∀ x place made heads proof, FewAlg ((Y.heldSeals x).pasted place made heads proof) each Any)
    (indexed : ∀ h name, (Y.outer (key name).1).inner.Honest h (index.evaluate h name) (key name).2)
    (opens : ∀ rows guard, CommitAndProve.Pr (openExp (aheadLinked (.of (P.behind Y.make)) compare P key index) rows guard) (fun _ => {some false}) ≤ 0)
    (held : ∀ x, Completeness (withTags Y.Tag Q).withLinks (directLinked (R := R.held compare x) (.of (Keyed.Kits.Root.heldBy compare P x)) (Keyed.Kits.Root.heldBy compare P x) (Kits.tagged (Y.heldSeals x) key)) (budgetOf (fun name => (Kits.tagged Y.seals key name).1) turns links N) 0) :
    Completeness Q.withLinks (aheadLinked (.of (P.behind Y.make)) compare P key index) (budgetOf (fun name => (key name).1) turns links N) 0 := by
  refine CommitKeys.ByKey.completeness (fun f => ⟨_, below_run f⟩) opens fun f names e => ?_
  obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (below_run f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let made := index.evaluate h; let X := Y.heldSeals x; let B := Keyed.Kits.Root.heldBy compare P x; let U := Steps.of (P.behind Y.make)
  refine ⟨sealedLinked (R := R.held compare x) (.of B) X B key index endRule, ⟨fun s => .done (Argument.Keys.withGroups (fun name => (key name).1) (keys U Y.seals (P.behind Y.make) key index endRule made), s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    Argument.Keys.withGroups (fun name => (key name).1) (keys (R := R.held compare x) (.of B) X B key index endRule made), ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    sealedServes (R := R.held compare x) (X := X) (P := B) (key := key) ⟨short.1, short.2 x⟩ (fun h name => (indexed h name).held _) (held x), fun p => ?_⟩
  iterate 2 · simp only [LinkingByKey.argument, CommitAndProve.run_bind, below_run, PMF.pure_bind]; rfl
  · simp only [U, Argument.commits, LinkingByKey.argument, Batching.argument, sealed, Steps.of, Keyed.Kits.Root.argument, Keyed.Kits.argument, Keyed.Kits.Root.Providers.behind, Keyed.Kits.Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run,
      Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [LinkingByKey.argument, Batching.linkingByKey, sealedLinks, Steps.of, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, CommitAndProve.run_bind, Outers.ByKit.kept_link (provider := P.kits) _ f x (Kits.zero id) st.2.2, PMF.bind_bind, PMF.bind_bind, PMF.bind_map]
      simp only [PMF.bind_bind, OracleAlgorithm.run, PMF.pure_bind, Function.comp_def]
      exact congrArg _ (funext fun _ => PMF.pure_bind ..)
    · simp only [LinkingByKey.argument, Batching.argument, sealedBatches, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [step_run, step_run, PMF.bind_bind, PMF.bind_bind, Kits.Proof.kept_batch (provider := P.kits) id f x id st.2.2, PMF.bind_map]
      simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine Eq.trans (congrArg _ (funext fun o => .trans ?_ (PMF.pure_bind ..).symm)) (PMF.bind_bind ..).symm
      simp only [X, Kits.Proof.pasted_held has]; exact PMF.pure_bind ..
  intro q _ keys a b
  have k : keys = commitKeys Y x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨Keyed.Kits.Root.Held.model_held (P := P) (key := Kits.zero key) (index := index) honest ((passes_iff (R.held compare x |>.run_verifyModel ..)).1 a), Keyed.Kits.Root.Held.safeguards_held (compare := compare) (P := P) (key := Kits.zero key) (index := index) has honest (CommitKeys.decides_iff.1 b)⟩, fun name request π yes => ?_⟩
  exact (passes_iff (run_ahead f (((), (commitKeys Y x).1), (), (commitKeys Y x).2) (Kits.zero key name, (made name).tag, (made name).sealed) ..)).2
    (Kits.Proof.held_step has honest h _ _ ((passes_iff (Kits.Proof.run_sealed (K := Y.held x) (X := X) (provider := B.kits) (key := key) (index := index) endRule f (Kits.zero key name, (made name).tag, (made name).sealed) ..)).1 ((congrArg (Yes f) (sealed_kits ..)).mp yes)))
theorem aheadHides {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
    (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {inner count ζ}
    (hidden : ZeroKnowledge (withTags Y.Tag Q).withLinks (directLinked T (P.behind Y.make) (Kits.tagged Y.seals key)) (budgetOf (fun name => (Kits.tagged Y.seals key name).1) turns links N) ((directSimulator T _ _ inner count).linked _) ζ) :
    ZeroKnowledge Q.withLinks (aheadLinked T compare P key index) (budgetOf (fun name => (key name).1) turns links N) ((aheadSimulator T compare P key index inner count).linked _)
      fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  let O := ahead T compare P key index
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + (K.last + 1) * m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + (K.last + 1) * m) Any :=
    FewAlg.bind makes (fun x _ => ⟨fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).1 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..),
      fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).2 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..)⟩) le_rfl
  exact CommitKeys.ByKey.zeroKnowledge (O := O) (fun f => ⟨_, below_run f⟩) brief (sealedHides (X := Y.seals) (key := key) short hidden)

/-! ## Pins -/

open Keyed.Kits.Outers.Own (modelDigest masterDigest modelOf safeguardOf checkModelAt checkSafeguardAt)
open Keyed.Kits.Outers.Own.Proof (eachGiven_iff checkAt_iff master_ofFn cut_joined)
namespace Proof
variable (T compare P key index) in
def relays : Relays (aheadLinked T compare P key index) (ownLinked T compare P key index) := let O := pins compare P key index
  { keys below := Argument.Keys.withGroups (A := (ownBatches T compare P key index).argument) (fun name => (key name).1) (O.keys (below.1, fun name => ((below.2 name).1.2, (below.2 name).2.2)))
    published := O.published
    proof p name := Sum.map (·, ()) (Prod.map (Option.map (·, ())) fun π => ((O.brought name p, π.1), π.2))
    state p s := (fun g => (s.1 g).map (·, ()), p, s.2) }
variable (compare P key index) in
def names (f : Hash) := (Keyed.Kits.Root.ahead compare P (Kits.zero key) index).keys (Keyed.Kits.Root.Proof.keys Y.seals _ (Kits.zero key) index endRule (index.evaluate (endRule.on f))) ((Keyed.Kits.Root.ahead compare P (Kits.zero key) index).index.evaluate (endRule.on f))
theorem own_run (f) : (own T compare P key index).index.run f = .pure (some ((pins compare P key index).keys (names compare P key index f))) :=
  (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.Kits.Root.Served.steady f)).trans (PMF.pure_bind ..))
theorem runs (f) : (relays T compare P key index).Runs f (Argument.Keys.withGroups (A := (ahead T compare P key index).argument) (fun name => (key name).1) (names compare P key index f)) := by
  refine ⟨(CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (CommitKeys.index_run (O := ahead T compare P key index) (below_run f))).trans (PMF.pure_bind ..)),
    (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (own_run (T := T) f)).trans (PMF.pure_bind ..)), fun model guard => ?_, fun p s name request => ?_⟩
  · simp only [Argument.commits, LinkingByKey.argument, Batching.argument, own, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  cases request
  · simp only [relays, LinkingByKey.argument, Batching.linkingByKey, ownLinks, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, List.length_map]
    erw [CommitAndProve.run_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind]
    exact congrArg _ (funext fun _ => congrArg (fun l => PMF.pure (_, l, _)) (Pins.ByKey.more (α := Link) ..))
  · simp only [relays, LinkingByKey.argument, Batching.argument, ownBatches, CommitKeys.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, List.head?_map]
    simp only [PMF.bind_bind, PMF.pure_bind]
    exact (congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_bind ..)))
def pinning (S : (aheadLinks T compare P key index).Simulator Unit) : (relays T compare P key index).Simulates (S.linked _) ((ownSimulator T compare P key index S).linked _) where
  state p s := (fun g => (s.1 g).map (·, ()), p, s.2)
  start := by
    simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]; rfl
  prove _ s x shown := by
    obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]
    iterate 3 exact congrArg (PMF.map · _) (funext fun o => Prod.ext rfl (Prod.ext (by dsimp only [Function.comp]; exact Pins.ByKey.more ..) rfl))
    exact congrArg (PMF.map · _) (funext fun _ => Prod.ext (congrArg (fun l => Sum.inr (l, _)) List.head?_map) rfl)
theorem own_of {h} {vk : Keyed.Kits.Root.OwnKey Y} {root masters} {x : KitFiles × Bytes} {link : Option Link} {request proof} (tied : (compare vk.1.1.1.1.1 (modelDigest root) x.1.digest (x.1.bond, vk.2)).evaluate h = true)
    (linked : ∀ l ∈ link, Check.at h (Once.checkLinks (K.part vk.1.1.1.1.1) vk.1.2 (x.1.digest, []) (masterDigest masters (K.guardOf vk.1.1.1.1.1), []) l.1 l.2) = some ())
    (rest : Check.at h (Outers.Own.checkAt vk.1 [x.1.digest] masters (link.map (·.1)) request ((x.1.file, x.2), proof)) = some ()) : Check.at h (Keyed.Kits.Root.checkOwn compare vk root masters x link request proof) = some () := by
  refine Keyed.Kits.Root.Served.guarded tied ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨(), ?_, rest⟩))
  cases link; exacts [rfl, linked _ rfl]
/-- What step 7 says to a batch. -/
def ownSays (compare : Twinned Y) (h : Hash) (vk : Keyed.Kits.Root.OwnKey Y) (c c' : List Commitment) : Option (BatchOf Asked) → (Link × Unit) ⊕ (Option (Link × Unit) × ((KitFiles × Bytes) × Shared) × List Own) → Bool
  | none, .inl _ => true
  | some batch, .inr (link, π) => allMarked (fun r o => (Check.at h (Keyed.Kits.Root.checkOwn compare (scored vk r.score) c c' π.1.1 (link.map (·.1)) r.request (proofFor π.1.2 o))).isSome) batch.marked π.2
  | _, _ => false
theorem run_own (f : Hash) (ck vk c c') : ∀ batch π, ((ownLinked T compare P key index).verify (ck, vk) c c' batch π).run f = .pure (ownSays compare (endRule.on f) vk c c' batch π)
  | none, .inl _ | none, .inr _ | some _, .inl _ => rfl
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => (CommitAndProve.run_bind ..).trans ((PMF.pure_bind ..).trans ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_eachMarked (fun _ _ => run_decides ..) ..)).trans (PMF.pure_bind ..))))
end Proof
variable {Q : Relation Key R.Rows K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {budget : Budget Key (Option (BatchOf Asked))}
theorem ownHides {S ζ} (below : ZeroKnowledge Q (aheadLinked T compare P key index) budget (LinkingByKey.Simulator.linked _ S) ζ) : ZeroKnowledge Q (ownLinked T compare P key index) budget ((ownSimulator T compare P key index S).linked _) ζ :=
  Relays.zeroKnowledge (fun f => ⟨_, runs f⟩) (pinning S) below
set_option maxHeartbeats 800000 in
theorem ownServes (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness Q (aheadLinked T compare P key index) budget α) : Completeness Q (ownLinked T compare P key index) budget α := by
  refine Relays.completeness (X := relays T compare P key index) below fun f => ⟨_, runs f, fun model guard => ?_, fun p => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, Batching.argument, own, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg₂ _ rfl (funext fun x => ?_)))
    simp only [Pins.argument, Keyed.Kits.Root.pins, CommitKeys.argument, Batching.argument, sealed, Keyed.Kits.Root.sealedBy, Keyed.Kits.Root.argument, Keyed.Kits.argument, master_ofFn, keeps]
  intro q keys a b
  let h := endRule.on f; let c' := (pins compare P key index).ofSafeguards p.2.1
  replace a := Keyed.Kits.Root.Proof.modelOnce_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit [(p.1.1.2 kit).1] ((p.1.1.2 kit).2 ++ p.1.2.2 kit) = (p.1.1.2 kit, p.1.2.2 kit) := cut_joined rfl (Once.Proof.under_iff.1 (a kit).1).1.2
  have d kit : masterDigest c' (K.guardOf kit) = (p.2.1.2 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit c' ((p.2.1.2 kit).2 ++ p.2.2.2 kit) = (p.2.1.2 kit, p.2.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit ck (k : Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString ck (p.1.1.2 kit) (p.1.2.2 kit)) = some ()) : Check.at h (checkModelAt kit ck [(p.1.1.2 kit).1] ((p.1.1.2 kit).2 ++ p.1.2.2 kit)) = some () := by
    rw [checkModelAt, e]; exact k
  have v kit ck (k : Check.at h (Once.checkUnder (K.part kit) (K.modes kit).randomString ck (p.2.1.2 kit) (p.2.2.2 kit)) = some ()) : Check.at h (checkSafeguardAt kit ck c' ((p.2.1.2 kit).2 ++ p.2.2.2 kit)) = some () := by
    rw [checkSafeguardAt, e']; exact k
  refine ⟨⟨CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact Keyed.Kits.Root.Served.guarded (a kit).2 (u kit _ (a kit).1)⟩), CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit _ (b kit).2⟩)⟩,
    fun name request π yes => (passes_iff (run_own ..)).2 ?_⟩
  let kit := (key name).1; let all := Proof.names compare P key index f
  replace yes := (passes_iff (run_ahead f all.1 (all.2 name).2 ..)).1 yes
  match request, π, yes with
  | none, .inl _, _ => rfl
  | some batch, .inr (link, π), yes =>
    obtain ⟨x, y⟩ := batchStep_iff.1 yes
    let O := pins compare P key index; let vk : Keyed.Kits.Root.OwnKey Y := O.key all name; let files : KitFiles × Bytes := O.brought name p
    have one (r : Asked) (o : Own) (z : Check.at h (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) ((key name).2, (all.2 name).2.2.1) (all.2 name).2.2.2 r.score
        ((p.1.1.2 kit).1, link.elim (p.1.1.2 kit).2 (·.1.1)) ((p.2.1.2 kit).1, link.elim (p.2.1.2 kit).2 (·.1.2)) r.request (proofFor π.1 o)) = some ()) :
        Check.at h (Keyed.Kits.Root.checkOwn compare (scored vk r.score) [p.1.1.1.1] c' files link r.request (proofFor π.1 o)) = some () := by
      refine own_of (a kit).2 (fun l m => ?_) (checkAt_iff.2 ⟨⟨u _ _ (a kit).1, v _ _ (b kit).2⟩, ?_⟩)
      · have := x l m; erw [d]; exact this
      · erw [e, e']; cases link <;> exact z
    have := allMarked_mono (fun r o z => isSome_unit.2 (one r o (isSome_unit.1 z))) _ _ y
    cases link <;> exact this
end KL.Keyed.InBatches.Rooted
