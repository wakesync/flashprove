-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootWrap.lean: completeness of kits under a root and under commit keys, from the kits that hold the indexes. After KL/KeyedOnceKitsWrap and KL/KeyedRootWrap. -/
import KL.KeyedOnceRootSystem
import KL.KeyedOnceKitsWrap
import KL.KeyedRootServes
import KL.KeyedRootGame
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound Indexed.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} {Y : K.Outers} (R : K.Root) (compare : Twinned Y)
/-- A whole one-time file of the weights, with the openings of its index. -/
def pasteWhole (made : Y.Made) (kit : K.Kit) (c : Commitment) (file : Bytes) : Det Bytes := ((Y.outer kit).keys (made kit)).1.elim (pure file) fun key =>
  (drawString (K.modes kit).randomString).bind fun string => key.paste (K.modes kit).model string c file (made kit false).word (made kit false).tree
/-- The twin's check on the pasted file. -/
def comparePasted (made : Y.Made) (kit : K.Kit) (root own : Commitment) (given : Bond.Given) : Det Bool := (pasteWhole made kit own given.2.2.1.1.weights).bind fun file =>
  compare kit root own ((given.1, given.2.1, ({ given.2.2.1.1 with weights := file }, given.2.2.1.2), given.2.2.2), (made kit false).tag, (made kit false).sealed)
/-- The root over the kits that hold these indexes. Twins are checked where the indexes are the honest ones. -/
def held (made : Y.Made) : (Y.held made).Root :=
  ⟨R.Rows, R.Coins, R.Files, R.head, R.commit, fun kit root own given => DeterministicOracleAlgorithm.underRule endRule (Y.make.bind fun found => if found = made then comparePasted compare made kit root own given else .done true), R.request, R.posted, R.made⟩
variable {R} (P : R.Providers Y.Made)
def heldBy (made : Y.Made) : (R.held compare made).Provider := ⟨Y.heldBy made (P.kits made), P.weights, P.names made, P.files made⟩
variable {compare P} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {takes}
namespace Held
theorem index_run {K : Kits} {R : K.Root} {X : K.Seals} {provider : R.Provider} {key} {index : Det (Key → Paths.Indexed X.Tag)} (f) :
    (sealed provider X key index).index.run f = .pure (some (Proof.keys X provider key index endRule (index.evaluate (endRule.on f)))) := by
  simp only [sealedBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
theorem givesKeys : (ahead compare P key index).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, index_run f⟩
theorem run_verify (hash : Hash) (keys vk) (model safeguard : Told K) : ∀ request proof, ((ahead compare P key index).linking.argument.verify (keys, vk) model safeguard request proof).run hash =
    PMF.pure (Outers.Proof.lastStep Y (endRule.on hash) (keys.1.2.1, keys.2.2) vk model.2 safeguard.2 request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
/-- Head and pasted rest are the pasted file. -/
theorem joined {N Secret Tag : Type} [DecidableEq N] {p : Committed N Secret} {h : Hash} {pieces key D} {made : Paths.Indexed Tag} (honest : Paths.Once.Honest p h ((drawString pieces).evaluate h) key D made.word made.tree) {sealed : Sealed} {π}
    (yes : Check.at h (checkOnce (Direct.part D p) pieces 0 sealed π) = some ()) : sealed.2 ++ (Once.pasted p pieces (key, made) sealed π).evaluate h =
      (key.elim (pure (sealed.2 ++ π)) fun key => (drawString pieces).bind fun string => key.paste p string sealed.1 (sealed.2 ++ π) made.word made.tree).evaluate h := by
  obtain _ | key := key; · rfl
  obtain ⟨⟨-, long⟩, q, yes⟩ := once_iff.1 yes
  obtain ⟨-, b⟩ := Paths.Once.paste_passes honest yes
  rw [List.take_left' (show sealed.2.length = 66 + p.indexLength from long)] at b
  simp only [Once.pasted, Option.elim_some, evaluate_bind, evaluate_pure, through_evaluate_bind]
  generalize (key.paste ..).evaluate h = out at b ⊢
  rw [← b]; exact List.take_append_drop ..
/-- What passes where the indexes are held passes, pasted, under their keys. -/
theorem model_held (honest : Y.Honest takes) {f told shown} : let h := endRule.on f; let x := Y.make.evaluate h; let keys := (commitKeys Y x).1; let O := ahead compare P key index
    (R.held compare x).passes f told shown = true → Check.at h (O.checkModel keys told ((O.pasteModel keys told shown).evaluate h)) = some () := by
  intro h x keys O yes
  have e : (O.pasteModel keys told shown).evaluate h = (shown.1, fun kit => (Once.pasted (K.modes kit).model (K.modes kit).randomString (keys.1 kit, x kit false) (told.2 kit) (shown.2 kit)).evaluate h) :=
    (through_evaluate_bind ..).trans ((through_evaluate_bind ..).trans (congrArg (Prod.mk _) (DeterministicOracleAlgorithm.evaluate_each ..)))
  have own kit : x kit = (Y.outer kit).make.evaluate h := congrFun Outers.Proof.make_eq kit
  have good kit : Paths.Once.Honest (K.modes kit).model h ((drawString (K.modes kit).randomString).evaluate h) ((Y.outer kit).keys (x kit)).1 ((Y.outer kit).direct (x kit) false) (x kit false).word (x kit false).tree := by
    rw [own]; exact (honest h kit).1.model
  rw [e]
  refine (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨(), at_forM.2 fun kit _ => Once.Proof.under_of_direct (good kit) (passes_at yes kit).1, at_forM.2 fun kit _ => ?_⟩)
  have k := (passes_at yes kit).2
  simp only [held, evaluate_underRule, through_evaluate_bind] at k
  erw [if_pos rfl] at k
  rw [comparePasted, through_evaluate_bind] at k
  rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]
  refine if_pos (.trans (congrArg (fun file => (compare kit told.1.1 (told.2 kit).1 ((_, _, (⟨file, _, _, _, _, _, _⟩, _), _), _)).evaluate h) (joined (good kit) (passes_at yes kit).1)) k)
theorem safeguards_held (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes) {h} {told : Told K} {shown : Shown K} : let x := Y.make.evaluate h; let keys := (commitKeys Y x).2; let O := ahead compare P key index
    Check.at h ((Y.held x).checkSafeguards told.2 shown.2) = some () → Check.at h (O.checkSafeguards keys told ((O.pasteSafeguards keys told shown).evaluate h)) = some () := by
  intro x keys O yes
  have e : (O.pasteSafeguards keys told shown).evaluate h = (shown.1, fun kit => (Once.pasted (K.part kit) (K.modes kit).randomString (keys kit, x kit true) (told.2 kit) (shown.2 kit)).evaluate h) :=
    (through_evaluate_bind ..).trans ((through_evaluate_bind ..).trans (congrArg (Prod.mk _) (DeterministicOracleAlgorithm.evaluate_each ..)))
  rw [e]; refine Outers.Proof.safeguards_iff.2 fun kit => ?_
  have u := Kits.Proof.safeguard_at (isSome_unit.2 yes) kit
  have good : (Y.outer kit).Honest h (x kit) := by rw [show x kit = _ from congrFun Outers.Proof.make_eq kit]; exact (honest h kit).1
  exact ⟨u.1, Once.Proof.under_of_direct (good.safeguard _ (has kit)) u.2⟩
end Held
variable {first each turns links N : ℕ} {Rel : Relation (Key × Y.Tag) R.Rows K.Safeguards Request Unit} {Rel' : Relation Key R.Rows K.Safeguards Request Unit}
open Outers.Proof (kept kept_steps) in
set_option maxHeartbeats 800000 in
/-- **Completeness under commit keys**, from that where the indexes are held. -/
theorem completeOnce (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes) (same : ∀ name tag, Rel.holds (name, tag) = Rel'.holds name ∧ Rel.takes (name, tag) = Rel'.takes name)
    (short : FewAlg index first Any ∧ ∀ x place made heads proof, FewAlg ((Y.heldSeals x).pasted place made heads proof) each Any)
    (indexed : ∀ h name, (Y.outer (key name).1.1).inner.Honest h (index.evaluate h name) (key name).1.2) (opened : ∀ x, Opens (P.at x))
    (below : ∀ x, Completeness Rel.withLinks (linking (heldBy compare P x) (Y.seals.names key)).argument (renewing links N turns) 0) :
    Completeness Rel'.withLinks (ahead compare P key index).linking.argument (renewing links N turns) 0 := by
  let Q := P.behind Y.make
  have opens : Opens Q := fun rows s r h => opened r.1 rows s r.2 h
  refine CommitKeys.completeness (fun f => ⟨_, Held.index_run f⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Proof.opening (key := Y.seals.names key) opens w s)) fun f names e => ?_
  · rw [Once.Proof.open_run (keys := (Proof.keys Y.seals _ key index endRule (index.evaluate (endRule.on f))).withCommitKeys) (by simp only [Linking.argument, CommitAndProve.run_bind, Held.index_run, PMF.pure_bind]; rfl),
      Once.Proof.open_run (keys := Argument.Keys.withCommitKeys (A := argument Q (Y.seals.names key)) (((), ()), fun name => (Y.seals.names key name, Y.seals.names key name))) rfl]
    simp only [Argument.opens, Linking.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (Held.index_run f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let made := index.evaluate h; let X := Y.heldSeals x; let B := heldBy compare P x
  refine ⟨(sealedLinking B X key index).argument, ⟨fun s => .done ((Proof.keys Y.seals _ key index endRule made).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Proof.keys X B key index endRule made).withCommitKeys, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    completeness (X := X) (provider := B) (key := key) same ⟨short.1, short.2 x⟩ (fun h name => (indexed h name).held _) (below x), fun p => ?_⟩
  iterate 2 · simp only [Linking.argument, CommitAndProve.run_bind, Held.index_run, PMF.pure_bind]; rfl
  · simp only [Argument.commits, Linking.argument, sealedBy, argument, Kits.argument, Providers.behind, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, sealedLinkingBy, linking, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [(kept_steps (provider := P.kits) _ f x (X.names key) st.2.2).2, PMF.bind_map]; rfl
    · simp only [Linking.argument, sealedBy, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading]
      erw [(kept_steps (provider := P.kits) _ f x (X.names key) st.2.2).1, PMF.bind_map]
      exact congrArg _ (funext fun o => congrArg (fun π => PMF.pure (Sum.inr (_, π), _)) (Once.Proof.pasted_held (has _) _ ..).symm)
  intro q _ keys a b
  have k : keys = commitKeys Y x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨Held.model_held honest ((passes_iff (run_verifyModel ..)).1 a), ?_⟩, fun name request π yes => (passes_iff (Held.run_verify ..)).2
    (Outers.Proof.lastStep_held has honest ((passes_iff (Proof.run_verify ..)).1 yes))⟩
  exact Held.safeguards_held has honest (CommitKeys.decides_iff.1 b)
end KL.Keyed.Kits.Root
