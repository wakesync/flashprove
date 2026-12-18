-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsWrap.lean: completeness of kits under commit keys, from the kits that hold the indexes, and all four properties. After KL/OnceSchemeSecure and KL/KeyedKitsWrap. -/
import KL.KeyedOnceKitsSteps
import KL.OnceSchemeSecure
import KL.KeyedKitsServes
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Kits.Outers
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound Indexed.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} {Y : K.Outers} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {takes}
  (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes)
namespace Proof
def kept (x) (st : (Y.heldBy x (provider x)).State) : (Y.serving provider).State := ⟨st.model, st.safeguards, ⟨x, st.randomness⟩, fun kit => ⟨x, st.state kit⟩, st.batches, st.links⟩
theorem kept_steps {N : Type} (key : N → K.Place × ℕ) (f x) (key' : N → (Y.held x).Place × ℕ) (st) : let A := Kits.linking (Y.serving provider) key; let B := Kits.linking (Y.heldBy x (provider x)) key'
    (∀ pk request, ((Kits.argument (Y.serving provider) key).prove pk (kept x st) request).run f = (((Kits.argument (Y.heldBy x (provider x)) key').prove pk st request).run f).map (Prod.map id (kept x))) ∧
    (A.renew ((), ()) (kept x st)).run f = ((B.renew ((), ()) st).run f).map fun o => (o.1, o.2.1, kept x o.2.2) := by
  refine ⟨fun ⟨⟨kit, mode⟩, c⟩ request => ?_, ?_⟩
  · have up (s) : (Function.update (fun j => (⟨x, st.state j⟩ : Σ x, ((provider x).service st.model st.safeguards j).State)) kit ⟨x, s⟩) = fun j => ⟨x, Function.update st.state kit s j⟩ := by
      funext j; by_cases e : j = kit
      · subst e; simp only [Function.update_self]
      · simp only [Function.update_of_ne e]
    simp only [Kits.argument, Provider.behind, LinkingService.behind, heldBy, kept, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_); split <;> simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    · exact congrArg _ (funext fun z => congrArg (fun s => PMF.pure (_, (⟨_, _, _, s, _, _⟩ : (Y.serving provider).State))) (up _))
    · exact congrArg (fun s => PMF.pure (_, (⟨_, _, _, s, _, _⟩ : (Y.serving provider).State))) (up _)
  · have k := Star.each_map (h := endRule.on f) (h' := endRule.on f) (f := fun kit => ((provider x).service st.model st.safeguards kit).link (st.state kit) (st.links + 1))
      (g := fun kit => ((Y.serving provider).service st.model st.safeguards kit).link ⟨x, st.state kit⟩ (st.links + 1)) (fun kit y => (y.1, ⟨x, y.2⟩)) fun kit => by
        simp only [Provider.behind, LinkingService.behind, Ride.run_bind, RandomizedOracleAlgorithm.run]; rfl
    simp only [Kits.linking, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
    exact (congrArg (PMF.bind · _) k).trans (PMF.bind_map ..)
theorem opens (each : ∀ x, Opens (provider x)) : Opens (Y.serving provider) := fun w s r h => each r.1 w s r.2 h
variable {h : Hash} {sealed : K.Kit → Sealed} {proof : K.Kit → Bytes}
theorem pasted_eq (keys) : let O := Y.ahead provider key index
    (O.pasteModel keys sealed proof).evaluate h = (fun kit => (Once.pasted (K.modes kit).model (K.modes kit).randomString ((keys kit).1, (Y.outer kit).make.evaluate h false) (sealed kit) (proof kit)).evaluate h) ∧
    (O.pasteSafeguards keys sealed proof).evaluate h = fun kit => (Once.pasted (K.part kit) (K.modes kit).randomString ((keys kit).1, (Y.outer kit).make.evaluate h true) (sealed kit) (proof kit)).evaluate h :=
  ⟨(DeterministicOracleAlgorithm.evaluate_each ..).trans (funext fun _ => through_evaluate_bind ..), (DeterministicOracleAlgorithm.evaluate_each ..).trans (funext fun _ => through_evaluate_bind ..)⟩
include has in
theorem pasted_held (x : Y.Made) (place made heads proof) : ((Y.heldSeals x).pasted place made heads proof).evaluate h = (Y.seals.pasted place made heads proof).evaluate h :=
  Once.Proof.pasted_held (X := (Y.outer place.1).inner) (has place.1) ((Y.outer place.1).direct (x place.1)) place.2 made (heads.1 place.1) (heads.2 place.1) proof
include honest
/-- What passes where the one-time indexes are held passes, pasted, under their keys. -/
theorem model_held : let x := Y.make.evaluate h; let keys := (Y.keysOf x).1; Check.at h ((Y.held x).checkModel sealed proof) = some () →
    Check.at h ((Y.ahead provider key index).checkModel keys sealed (((Y.ahead provider key index).pasteModel keys sealed proof).evaluate h)) = some () := by
  dsimp only; rw [(pasted_eq _).1, make_eq]; refine fun yes => model_iff.2 fun kit => ?_
  have k := Kits.Proof.model_at (isSome_unit.2 yes) kit
  exact ⟨k.1, (Once.Proof.under_of_direct (honest h kit).1.model k.2)⟩
include has
theorem safeguards_held : let x := Y.make.evaluate h; let keys := (Y.keysOf x).2; Check.at h ((Y.held x).checkSafeguards sealed proof) = some () →
    Check.at h ((Y.ahead provider key index).checkSafeguards keys sealed (((Y.ahead provider key index).pasteSafeguards keys sealed proof).evaluate h)) = some () := by
  dsimp only; rw [(pasted_eq _).2, make_eq]; refine fun yes => safeguards_iff.2 fun kit => ?_
  have k := Kits.Proof.safeguard_at (isSome_unit.2 yes) kit
  exact ⟨k.1, (Once.Proof.under_of_direct ((honest h kit).1.safeguard _ (has kit)) k.2)⟩
theorem links_held : let x := Y.make.evaluate h; (Y.held x).checkLinks = checkLinks (fun kit => ((Y.keysOf x).1 kit).1, fun kit => ((Y.keysOf x).2 kit).1) := by
  rw [make_eq]; funext m g l π
  exact congrArg K.forAll (funext fun kit => congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a ((m kit).1, (l kit).1) (π kit).1 >>= fun _ => b ((g kit).1, (l kit).2) (π kit).2)
    (Once.Proof.linked_of_direct (honest h kit).1.model (K.modes kit).modelLink) (Once.Proof.linked_of_direct ((honest h kit).1.safeguard _ (has kit)) (K.modes kit).safeguardLink))
theorem lastStep_held {vk m g r π} : let x := Y.make.evaluate h
    Seals.Proof.lastStep (Y.heldSeals x) h vk m g r π = true → lastStep Y h (fun kit => ((Y.keysOf x).1 kit).1, fun kit => ((Y.keysOf x).2 kit).1) vk m g r π = true := by
  intro x
  have e : (Y.held x).checkLinks = _ := links_held has honest
  match r, π with
  | none, .inl _ => exact fun yes => by rwa [Seals.Proof.lastStep, e] at yes
  | some _, .inr (none, _) => exact fun yes => isSome_unit.2 (Once.Proof.request_held (has _) _ (isSome_unit.1 yes))
  | some _, .inr (some _, _) => exact fun yes => by rw [Seals.Proof.lastStep, e, Bool.and_eq_true] at yes; exact Bool.and_eq_true_iff.2 ⟨yes.1, isSome_unit.2 (Once.Proof.request_held (has _) _ (isSome_unit.1 yes.2))⟩
  | none, .inr _ | some _, .inl _ => exact nofun
omit honest has
theorem index_run {K : Kits} {X : K.Seals} {provider key} {index : Det (Key → Paths.Indexed X.Tag)} (f) : (X.argument provider key index).index.run f = .pure (some (Seals.Proof.keys X provider key index endRule (index.evaluate (endRule.on f)))) := by
  simp only [Seals.argumentBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
theorem givesKeys : (Y.ahead provider key index).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, index_run f⟩
end Proof
open KL.Keyed.Kits.Outers.Proof
variable {first each turns links N : ℕ} {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
  (short : FewAlg index first Any ∧ ∀ x place made heads proof, FewAlg ((Y.heldSeals x).pasted place made heads proof) each Any)
  (indexed : ∀ h name, (Y.outer (key name).1.1).inner.Honest h (index.evaluate h name) (key name).1.2) (opened : ∀ x, Opens (provider x))
  (below : ∀ x, Completeness R.withLinks (Kits.linking (Y.heldBy x (provider x)) (Y.seals.names key)).argument (renewing links N turns) 0)
include has honest same short indexed opened below
theorem completeness : Completeness R'.withLinks (Y.ahead provider key index).linking.argument (renewing links N turns) 0 := by
  refine CommitKeys.completeness (fun f => ⟨_, index_run f⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Kits.Proof.Serving.opening (key := Y.seals.names key) (opens opened) w s)) fun f names e => ?_
  · rw [Once.Proof.open_run (keys := (Seals.Proof.keys Y.seals _ key index endRule (index.evaluate (endRule.on f))).withCommitKeys) (by simp only [Linking.argument, CommitAndProve.run_bind, index_run, PMF.pure_bind]; rfl),
      Once.Proof.open_run (keys := (Kits.Proof.keys ..).withCommitKeys) rfl]
    simp only [Argument.opens, Linking.argument, Seals.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (index_run f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let made := index.evaluate h; let X := Y.heldSeals x; let P := Y.heldBy x (provider x)
  refine ⟨(X.linking P key index).argument, ⟨fun s => .done ((Seals.Proof.keys Y.seals _ key index endRule made).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Seals.Proof.keys X P key index endRule made).withCommitKeys, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    Seals.completeness (X := X) (provider := P) (key := key) same ⟨short.1, short.2 x⟩ (fun h name => (indexed h name).held _) (below x), fun p => ?_⟩
  iterate 2 · simp only [Linking.argument, CommitAndProve.run_bind, index_run, PMF.pure_bind]; rfl
  · simp only [Argument.commits, Linking.argument, Seals.argumentBy, Kits.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, Seals.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [(kept_steps _ f x (X.names key) st.2.2).2, PMF.bind_map]; rfl
    · simp only [Linking.argument, Seals.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, X, Proof.pasted_held has]
      erw [(kept_steps _ f x (X.names key) st.2.2).1, PMF.bind_map]
      rfl
  intro q _ keys a b
  have k : keys = Y.keysOf x := through_evaluate_bind ..
  rw [k]
  exact ⟨⟨model_held honest (CommitKeys.decides_iff.1 a), safeguards_held has honest (CommitKeys.decides_iff.1 b)⟩, fun name request π yes => (passes_iff (Proof.run_verify ..)).2
    (lastStep_held has honest ((passes_iff (Seals.Proof.run_verify ..)).1 yes))⟩
variable {e e' model safeguards} {n m : ℕ} {β ε : ℕ → ℝ≥0∞} {S : (Kits.linking (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ ζ'}
/-- **All four**, with what one game gives under these keys. -/
theorem secure (few : N ≤ turns) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    (pasted : ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (joins : K.Joins e e' model safeguards) (bound : K.Opened e e' (index.underRule endRule) β) (within : ∀ q, β (q + n) ≤ ε q)
    (hidden : ZeroKnowledge R.withLinks (Kits.linking (Y.serving provider) (Y.seals.names key)).argument (renewing links N turns) S.linked ζ)
    (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') :
    let O := Y.ahead provider key index; let A := O.linking.argument; let E := Y.seals.extractor _ key index model safeguards; let E' := O.linking.extractor (O.extractor E)
    Soundness R'.withLinks A E' (fun a b => ε (a + b)) →
    (CheatsAtMost A E' (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
      CheatsAtMost A E' (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b)) →
    (O.named E (Y.seals.simulator _ key index S)).Secure R' N links turns 0 (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  intro O A E E' sound members
  let P := Y.serving provider
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) m Any := FewAlg.bind once.1 (fun x _ => pastes x) le_rfl
  have ruled : O.index.underRule endRule = O.index := (Once.Proof.ruled_bind ..).trans (by rw [once.2]; rfl)
  refine CommitKeys.secure (β := β) (fun f => ⟨_, index_run f⟩) brief ruled few (completeness has honest same short indexed opened below) sound members ⟨?_, ?_⟩ within
    (Seals.zeroKnowledge (X := Y.seals) (provider := P) (key := key) same ⟨short.1, pasted⟩ hidden) small <;>
  refine Indexed.Proof.cheats_of (A := (Y.seals.linking P key index).argument) (keys := fun made => (Seals.Proof.keys Y.seals P key index endRule made).withCommitKeys) (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
    (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · exact otherModel joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) bound id fun _ _ m => m.2
  · exact otherSafeguards joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) bound id fun _ _ m => m.2
end KL.Keyed.Kits.Outers
