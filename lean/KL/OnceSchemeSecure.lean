-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeSecure.lean: all four properties under commit keys, from the arguments that hold the indexes and from one game after the indexer. After KL/PathsSchemeWrap and KL/PathsSchemeLate. -/
import KL.OnceSchemeSound
import KL.PathsOuterRecast
import KL.KeyedServes
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Once
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {Y : Outer (Indexed.paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ} {index : Det (Key → Paths.Indexed Tag)}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
  {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞} {takes : (Bool → Paths.Indexed Tag) → Check Unit}
open KL.Keyed.Once.Proof
variable (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
variable {first first' each each' turns links N : ℕ} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits' : M → List ClientRequest → Prop}
  (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1)
variable (key Valid' IsVerdict' Admits') in
abbrev tagged (place : Mode × Tag → M) := (relation (fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)) Valid' IsVerdict' Admits').withLinks
variable (Y part Fits provider key) in
/-- The argument that holds all indexes, at the tags of these one-time indexes. -/
abbrev heldLinks (place : Mode × Tag → M) (x : Bool → Paths.Indexed Tag) := Indexed.directLinks (modes := held modes (Y.direct x)) (Direct.part (Y.direct x true) part) Fits (provider x) place key
namespace Proof
def kept (x) (st : (provider x).State) : (serving Y part provider).State := ⟨st.weights, st.safeguard, ⟨x, st.randomness⟩, ⟨x, st.state⟩, st.batches, st.links⟩
theorem kept_steps {K : Type} {key : K → M × ℕ} (f x st) : let A := Keyed.linking modes part Fits (serving Y part provider) key; let B := Keyed.linking modes part Fits (provider x) key
    (∀ pk request, ((Keyed.argument modes part Fits (serving Y part provider) key).prove pk (kept x st) request).run f = (((Keyed.argument modes part Fits (provider x) key).prove pk st request).run f).map (Prod.map id (kept x))) ∧
    (A.renew ((), ()) (kept x st)).run f = ((B.renew ((), ()) st).run f).map fun o => (o.1, o.2.1, kept x o.2.2) := by
  refine ⟨fun pk request => ?_, ?_⟩ <;> simp only [Keyed.argument, Keyed.linking, Provider.behind, LinkingService.behind, kept, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun y => ?_); split <;> simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> rfl
theorem pure_inj {α} {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl : a ∈ (PMF.pure b).support)
include has honest in
/-- What passes where the one-time indexes are held passes under their keys. -/
theorem lastStep_held {P h} {check check' : Sealed → Sealed → Request → P → Check Unit} (same : ∀ m g r π, Check.at h (check' m g r π) = some () → Check.at h (check m g r π) = some ()) {m g r π} :
    let x := Y.make.evaluate h; lastStep (modes := held modes (Y.direct x)) (Direct.part (Y.direct x true) part) h (none, none) check' m g r π = true → lastStep part h (Y.keys x) check m g r π = true := by
  intro x
  have e : checkLinks (modes := held modes (Y.direct x)) (Direct.part (Y.direct x true) part) (none, none) m g = checkLinks part (Y.keys x) m g := by
    funext l π; exact congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a (m.1, l.1) π.1 >>= fun _ => b (g.1, l.2) π.2) (linked_of_direct (honest h).1.model modes.modelLink) (linked_of_direct ((honest h).1.safeguard _ has) modes.safeguardLink)
  match r, π with
  | none, .inl _ => exact fun yes => by rwa [lastStep, e] at yes
  | some _, .inr (none, _) => exact fun yes => isSome_unit.2 (same _ _ _ _ (isSome_unit.1 yes))
  | some _, .inr (some _, _) => exact fun yes => by rw [lastStep, e, Bool.and_eq_true] at yes; exact Bool.and_eq_true_iff.2 ⟨yes.1, isSome_unit.2 (same _ _ _ _ (isSome_unit.1 yes.2))⟩
  | none, .inr _ | some _, .inl _ => exact nofun
theorem open_run {K G Rq} {A : Argument 256 K Weights G Rq} {f keys w s} (e : A.index.run f = .pure (some keys)) : (openExp A w s).run f = ((A.opens keys.1 w s).run f).map some := by
  simp only [openExp, Argument.withKeys, CommitAndProve.run_bind, e, PMF.pure_bind]; rfl
theorem opens (each : ∀ x, Opens (provider x)) : Opens (serving Y part provider) := fun w s r h => each r.1 w s r.2 h
end Proof
include has honest valid verdict admits
theorem completeAhead (short : ∀ x, FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h name, Y.inner.Honest h (index.evaluate h name) (key name).1) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (tagged key Valid' IsVerdict' Admits' place) (heldLinks Y part Fits provider key place x).argument (renewing links N turns) 0) :
    Completeness (relation key Valid IsVerdict Admits).withLinks (ahead Y part Fits provider key index).linking.argument (renewing links N turns) 0 := by
  have runs {modes : Modes M Weights Safeguard ℕ} {X : Sealing (Indexed.paired modes place)} {part Fits provider} (f) : (Indexed.argument X part Fits provider key index).index.run f = .pure (some (Indexed.Proof.keys X part Fits provider key index endRule (index.evaluate (endRule.on f)))) := by
    simp only [Indexed.argumentBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
  refine CommitKeys.completeness (fun f => ⟨_, runs f⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Keyed.Proof.Serving.opening (Fits := Fits) (key := fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)) (opens (Y := Y) opened) w s)) fun f names e => ?_
  · rw [open_run (keys := (Indexed.Proof.keys Y.inner part Fits _ key index endRule (index.evaluate (endRule.on f))).withCommitKeys) (by simp only [Linking.argument, CommitAndProve.run_bind, runs, PMF.pure_bind]; rfl), open_run (keys := (Keyed.Proof.Sound.keys ..).withCommitKeys) rfl]
    simp only [Argument.opens, Linking.argument, Indexed.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (pure_inj (e.symm.trans (runs f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let D := Y.direct x; let made := index.evaluate h
  refine ⟨(Indexed.linking (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key index).argument, ⟨fun s => .done ((Indexed.Proof.keys Y.inner part Fits _ key index endRule made).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Indexed.Proof.keys _ _ Fits _ key index endRule made).withCommitKeys, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩, Indexed.completeness valid verdict admits (short x) (fun h name => (indexed h name).held D) (below x), fun p => ?_⟩
  iterate 2 · simp only [Linking.argument, CommitAndProve.run_bind, runs, PMF.pure_bind]; rfl
  · simp only [Argument.commits, Linking.argument, Indexed.argumentBy, Keyed.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, Indexed.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [(kept_steps f x st.2.2).2, PMF.bind_map]; rfl
    · simp only [Linking.argument, Indexed.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, pasted_held has]
      erw [(kept_steps f x st.2.2).1, PMF.bind_map]; rfl
  intro q _ keys a b
  have k : keys = Y.keys x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨(congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct (honest h).1.model (CommitKeys.decides_iff.1 a)),
    (congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct ((honest h).1.safeguard _ has) (CommitKeys.decides_iff.1 b))⟩, fun name request π yes => (passes_iff (run_ahead ..)).2 ?_⟩
  refine lastStep_held has honest (fun _ _ _ _ => request_held has D) (Eq.trans ?_ ((passes_iff (Indexed.Proof.run_verify ..)).1 yes))
  rcases request with _ | _ <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem completeLate (tag : Tag) (short : ∀ x, (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h mode, Y.inner.Honest h ((Y.inner.make mode).evaluate h) mode) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (tagged key Valid' IsVerdict' Admits' place) (heldLinks Y part Fits provider key place x).argument (renewing links N turns) 0) :
    Completeness (relation key Valid IsVerdict Admits).withLinks (late Y part Fits provider key).linking.argument (renewing links N turns) 0 := by
  refine CommitKeys.completeness (fun f => ⟨Late.Proof.namesBy (X := Y.inner) (part := part) Fits _ key endRule, rfl⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Keyed.Proof.Serving.opening (Fits := Fits) (key := fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)) (opens (Y := Y) opened) w s)) fun f names e => ?_
  · rw [open_run (keys := (Late.Proof.namesBy (X := Y.inner) (part := part) Fits _ key endRule).withCommitKeys) rfl, open_run (keys := (Keyed.Proof.Sound.keys ..).withCommitKeys) rfl]
    simp only [Argument.opens, Linking.argument, Late.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (pure_inj (a := some (Late.Proof.namesBy (X := Y.inner) (part := part) Fits _ key endRule)) e)
  let h := endRule.on f; let x := Y.make.evaluate h; let D := Y.direct x
  refine ⟨(Late.linking (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key).argument, ⟨fun s => .done ((Late.Proof.namesBy (X := Y.inner) (part := part) Fits _ key endRule).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Late.Proof.namesBy (modes := held modes D) (X := Y.inner.held D) (part := Direct.part (D true) part) Fits (provider x) key endRule).withCommitKeys, ⟨rfl, rfl, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩, Late.completeness (modes := held modes D) (X := Y.inner.held D) tag valid verdict admits (short x) (fun h mode => (indexed h mode).held D) (below x), fun p => ?_⟩
  · simp only [Argument.commits, Linking.argument, Late.argumentBy, Keyed.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, Late.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [(kept_steps f x st.2.2).2, PMF.bind_map]; rfl
    · simp only [Linking.argument, Late.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, pasted_held has]
      erw [(kept_steps f x st.2.2).1, PMF.bind_map]; rfl
  intro q _ keys a b
  have k : keys = Y.keys x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨(congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct (honest h).1.model (CommitKeys.decides_iff.1 a)),
    (congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct ((honest h).1.safeguard _ has) (CommitKeys.decides_iff.1 b))⟩, fun name request π yes => (passes_iff (run_late ..)).2 ?_⟩
  replace yes := (passes_iff (Late.Proof.run_verify ..)).1 yes
  refine lastStep_held has honest (check' := Late.checkRequest (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (key name)) (fun _ _ _ _ y => ?_) ?_
  · obtain ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans y); exact (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, u, request_held has D v⟩)
  have both {m g r} {π : (Tag × Bytes) × Keyed.Proof} (u : (Check.at h (Y.inner.take ((key name).1, π.1.1) π.1.2)).isSome = true) (v : (Check.at h (Indexed.checkRequest (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits ((key name).1, π.1.1) π.1.2 (key name).2 m g r π.2)).isSome = true) :
      (Check.at h (Late.checkRequest (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (key name) m g r π)).isSome = true := isSome_unit.2 ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, isSome_unit.1 u, isSome_unit.1 v⟩))
  match request, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (none, _), yes => exact let ⟨u, v⟩ := Bool.and_eq_true_iff.1 yes; both u v
  | some _, .inr (some _, _), yes => exact let ⟨u, v⟩ := Bool.and_eq_true_iff.1 yes; let ⟨v, w⟩ := Bool.and_eq_true_iff.1 v; Bool.and_eq_true_iff.2 ⟨v, both u w⟩
  | none, .inr (_, _), yes => exact absurd (Bool.and_eq_true_iff.1 yes).2 nofun
variable {n m : ℕ} {β : ℕ → ℝ≥0∞} (few : N ≤ turns) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
  (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
  (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (tagged key Valid' IsVerdict' Admits' place) (heldLinks Y part Fits provider key place x).argument (renewing links N turns) 0)
  (opens : let A := Indexed.direct part Fits (serving Y part provider) place key; let E := Keyed.extractor _ _ _ _ _ model safeguard
    CheatsAtMost A E (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) (fun a b => β (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b))
  {S : (Indexed.directLinks part Fits (serving Y part provider) place key).Simulator Unit} {ζ ζ'} (hidden : ZeroKnowledge (tagged key Valid' IsVerdict' Admits' place) (Indexed.directLinks part Fits (serving Y part provider) place key).argument (renewing links N turns) S.linked ζ)
include few once pastes opened below opens hidden
/-- **All four**, where the indexer makes a seal for each key. -/
theorem secureAhead (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (short' : ∀ x mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (plain : index.underRule endRule = index) (indexed : ∀ h name, Y.inner.Honest h (index.evaluate h name) (key name).1) (within : ∀ q, β (q + (n + first)) ≤ ε q)
    (after : AnyFiles.After (both index Y.make) (Y.Wrong takes part model safeguard Valid IsVerdict) ε) (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * (n + m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') :
    ((ahead Y part Fits provider key index).named (Indexed.extractor _ part Fits _ key index model safeguard) (Indexed.simulator _ part Fits _ key index S)).Secure (relation key Valid IsVerdict Admits) N links turns 0
      (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  let O := ahead Y part Fits provider key index; let P := serving Y part provider
  have runs (f) : ∃ names, (Indexed.argument Y.inner part Fits P key index).index.run f = .pure (some names) := ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl⟩
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
    FewAlg.bind once.1 (fun x _ => ⟨fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
  have ruled : O.index.underRule endRule = O.index := (ruled_bind ..).trans (by rw [once.2]; rfl)
  rw [← show (both index Y.make).underRule endRule = both index Y.make by simp only [both, ruled_bind, plain, once.2]; rfl] at after
  let W := Indexed.Proof.wraps Fits P key (⟨plain.symm ▸ short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩ : Indexed.Proof.Brief Y.inner index (part := part) endRule _ _) 0
  let B := (Indexed.directLinks part Fits P place key).argument; let E := (Indexed.directLinks part Fits P place key).extractor (Keyed.extractor _ _ _ _ _ model safeguard)
  have a : CheatsAtMost B E (fun keys cm _ (x : Weights × B.ModelCoins) => B.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) fun a b => β (a + b) := fun a b St c p x => opens.1 a b St (c ·.withCommitKeys) p fun _ => x _
  have b : CheatsAtMost B E (fun keys _ cm' (x : Safeguard × B.SafeguardsCoins) => B.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b) := fun a b St c p x => opens.2 a b St (c ·.withCommitKeys) p fun _ => x _
  let A := (Indexed.linking Y.inner part Fits P key index).argument; let E' := (Indexed.linking Y.inner part Fits P key index).extractor (Indexed.extractor _ part Fits _ key index model safeguard)
  have u : CheatsAtMost A E' (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) fun a b => β (a + first + b) :=
    W.cheats (ε := fun a b => β (a + b)) id (fun _ => id) a (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => rfl) fun _ _ _ _ => id
  have v : CheatsAtMost A E' (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + first + b) :=
    W.cheats (ε := fun a b => β (a + b)) id (fun _ => id) b (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => rfl) fun _ _ _ _ => id
  simp only [Nat.add_right_comm _ first] at u v
  exact CommitKeys.secure (β := fun q => β (q + first)) runs brief ruled few (completeAhead has honest valid verdict admits (fun x => ⟨short.1, short' x⟩) indexed opened below) (soundAhead has honest after fun h name => (indexed h name).taken)
    (membersAhead honest after) ⟨u, v⟩ (fun q => by rw [Nat.add_assoc]; exact within q) (Indexed.zeroKnowledge valid verdict admits short hidden) small
/-- **All four**, where each proof brings the seal of its batch. -/
theorem secureLate (tag : Tag) (short : (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (short' : ∀ x mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h mode, Y.inner.Honest h ((Y.inner.make mode).evaluate h) mode) (within : ∀ q, β (q + n) ≤ ε q)
    (after : AnyFiles.After Y.make (Y.Wrong takes part model safeguard Valid IsVerdict) ε) (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * (n + m)) + turns * (each + first)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') :
    ((late Y part Fits provider key).named (Late.extractor _ part Fits _ key model safeguard) (Late.simulator _ part Fits _ key S)).Secure (relation key Valid IsVerdict Admits) N links turns 0
      (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  let O := late Y part Fits provider key; let P := serving Y part provider
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
    FewAlg.bind once.1 (fun x _ => ⟨fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
  have ruled : O.index.underRule endRule = O.index := (ruled_bind ..).trans (by rw [once.2]; rfl)
  rw [← once.2] at after
  let names := Late.Proof.namesBy (X := Y.inner) (part := part) Fits P key endRule
  exact CommitKeys.secure (fun _ => ⟨names, rfl⟩) brief ruled few (completeLate has honest valid verdict admits tag (fun x => ⟨short.1, short' x⟩) indexed opened below) (soundLate has honest after) (membersLate honest after)
    ⟨fun a b St c p x => opens.1 a b St (fun _ => c names.withCommitKeys) p fun _ => x _, fun a b St c p x => opens.2 a b St (fun _ => c names.withCommitKeys) p fun _ => x _⟩ within (Late.zeroKnowledge tag valid verdict admits short hidden) small
end KL.Keyed.Once
