-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetWraps.lean: the steps of KL/PickedWraps, PickedByKeyStep and PickedKitsWraps for simulators that follow the oracle. -/
import KL.PickedSetStep
import KL.PickedKitsWraps
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open VerifiableInference.Given Setting Proof
variable {Key Model Safeguards Request Group : Type} {l : Trace 256} {ζ : ℕ → ℝ≥0∞} {group : Key → Group}
open Try.ByKey in
open Try (seen down_bound pick Good claimed) in
theorem Setting.HidesBy.inOrder {kept} {X : NamedByKey 256 Key Model Safeguards Request Unit Group} {R R' : Relation Key Model Safeguards Request Unit} (T : Try (R.showing kept) X.argument) {tried} {N links : Group → ℕ} {turns} (stays : ∀ key, group (tried key) = group key) {S : Oracle 256 → X.linking.Simulator Unit}
    (hidden : HidesBy l R'.withLinks (X.linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (S · |>.linked group) ζ) (asked : Key → Key × Bool) (kin : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key model guard request, R.holds key model guard request → R.takes key request → let bit := kept key model guard request; let ran := ranAt tried key bit
      (R'.holds ran model guard request ∧ R'.takes ran request) ∧ asked ran = (key, bit)) :
    HidesBy l (R.showing kept).withLinks ((X.inOrder T tried).linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (fun f => (T.simulatorByKey tried (S f)).linked group) ζ := by
  obtain ⟨A, L, E, _⟩ := X
  have fair {m s Z} (k : Fair (R.showing kept).withLinks ((T.byKey tried L).argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s Z) :
      (∀ v x, Z v = some x → Good (R.showing kept) tried asked m s x) ∧ Fair R'.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s (asker asked m s Z) := by
    refine ⟨fun v x e r y => ⟨⟨(k v x e).1 r y, (k v x e).2.1 r y⟩, (runs _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2⟩, fun v _ e => ?_⟩
    obtain ⟨⟨key, request⟩, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b, c⟩ := k _ _ u
    refine ⟨by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.1, by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.2, ?_⟩
    have u (y : (Key × Option Request) × (L.argument group).Proof) : group (y.1.2.elim y.1.1 fun _ => (asked y.1.1).1) = group y.1.1 := by cases y.1.2; exacts [rfl, kin _]
    have w : group (request.elim key fun r => ranAt tried key ((R.showing kept).shown key m s r)) = group key := by cases request; exacts [rfl, ran_group stays ..]
    simp only [byGroup, List.filter_map, List.map_map, u, w, renewing, seen, Try.ByKey.back, pick, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def] at c ⊢; exact c
  intro m s t V Z k bound
  exact Below.map _ (fun f => (real_eq (V := V) stays (fair k).1 f).1) (fun f => ideal_eq stays (fair k).1 R' (S f)) (hidden m s t (watcher asked V) _ (fair k).2 fun _ => down_bound _ _ _ (bound _))
end CommitAndProve.Preprocessing
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
local notation "Det" => DeterministicOracleAlgorithm
variable {l : QueryLog}
theorem CommitKeys.hidesBy {Key Model Safeguards Request Shown : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {O : CommitKeys L} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget}
    (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
    {S : CommitAndProve.Oracle 256 → L.Simulator Shown} {ζ} (below : HidesBy l R L.argument budget (S · |>.linked) ζ) : HidesBy l R O.linking.argument budget (fun f => (O.simulator (S f)).linked) fun t => ζ (t + (first + 2 * each)) + stuckAt l := by
  refine HidesBy.lifts (X := O.lifts Indexed.Proof.plainly) (fun f e => let ⟨_, k⟩ := steady f; ⟨_, _, CommitKeys.runs e.symm k⟩) (fun start => Indexed.Proof.few_of (Q := Any) ?_) (fun f => CommitKeys.simulates (S f)) below
  simp only [CommitKeys.lifts, Indexed.Proof.plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
open CommitKeys.ByKey Indexed.Proof in
theorem CommitKeys.ByKey.hidesBy {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {O : CommitKeys L} {M : LinkingByKey A Group} {check} {group : Key → Group} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget}
    (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
    {S : CommitAndProve.Oracle 256 → M.Simulator Shown} {ζ} (below : HidesBy l R (M.argument group) budget (S · |>.linked group) ζ) : HidesBy l R ((O.byKey M check).argument group) budget (fun f => (O.simulatorByKey check (S f)).linked group) fun t => ζ (t + (first + 2 * each)) + stuckAt l := by
  refine HidesBy.lifts (X := lifts O M check group plainly) (fun f e => let ⟨_, k⟩ := steady f; ⟨_, _, runs e.symm k⟩) (fun start => few_of (Q := Any) ?_) (fun f => simulates (S f)) below
  simp only [lifts, plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
section
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop} {key : Key → Mode × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)}
  {first each turns links N : ℕ} {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Valid' : M → Weights → List Token → List Token → Prop} {IsVerdict' : M → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {Admits : Mode → List ClientRequest → Prop} {Admits' : M → List ClientRequest → Prop} (valid : ∀ m, Valid' (place m) = Valid m.1) (verdict : ∀ m, IsVerdict' (place m) = IsVerdict m.1) (admits : ∀ m, Admits' (place m) = Admits m.1)
include valid verdict admits
section
variable {X : Sealing (Indexed.paired modes place)} {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {S : CommitAndProve.Oracle 256 → (Indexed.directLinks part Fits provider place key).Simulator Unit} {ζ}
  (below : HidesBy l (Once.tagged key Valid' IsVerdict' Admits' place) (Indexed.directLinks part Fits provider place key).argument (renewing links N turns) (S · |>.linked) ζ)
include below
open Indexed Indexed.Proof in
theorem Indexed.hidesBy (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (pasted X part mode made model safeguard proof) each Any) :
    HidesBy l (relation key Valid IsVerdict Admits).withLinks (Indexed.linking X part Fits provider key index).argument (renewing links N turns) (fun f => (Indexed.simulator X part Fits provider key index (S f)).linked) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Brief X index (part := part) plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Brief X index (part := part) endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal f : idealExp (relation key Valid IsVerdict Admits).withLinks (Indexed.linking X part Fits provider key index).argument (Indexed.simulator X part Fits provider key index (S f)).linked model guard V Z =
      idealExp (relation key Valid IsVerdict Admits).withLinks (linkingBy X part Fits provider key index plainly).argument (Indexed.simulator X part Fits provider key index (S f)).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]
  exact Below.ruled (fun h e => real_same (Fits := Fits) (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesBy.wraps (X := wraps Fits provider key brief turns) (carries brief valid verdict admits) (fun f => simulates brief (S f)) below model guard t V Z fair bound)
open Keyed.Late Keyed.Late.Proof in
theorem Late.hidesBy (tag : Tag) (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any) :
    HidesBy l (relation key Valid IsVerdict Admits).withLinks (Late.linking X part Fits provider key).argument (renewing links N turns) (fun f => (Late.simulator X part Fits provider key (S f)).linked) fun queries => ζ (queries + turns * (each + first)) + stuckAt l := by
  have brief : Brief X (part := part) Indexed.Proof.plainly first each := ⟨fun _ => (Indexed.Proof.plainly_eq _).symm ▸ short.1 _, fun _ _ _ _ _ => (Indexed.Proof.plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have ideal f : idealExp (relation key Valid IsVerdict Admits).withLinks (Late.linking X part Fits provider key).argument (Late.simulator X part Fits provider key (S f)).linked model guard V Z =
      idealExp (relation key Valid IsVerdict Admits).withLinks (linkingBy X part Fits provider key Indexed.Proof.plainly).argument (Late.simulator X part Fits provider key (S f)).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]
  exact Below.ruled (fun h e => Late.Proof.real_same (X := X) (Fits := Fits) (provider := provider) (key := key) (rule := Indexed.Proof.plainly) e.symm model guard V Z)
    (HidesBy.lazily (X := lazily Fits provider key tag brief turns) (carries brief valid verdict admits) (fun f => simulates brief (S f)) below model guard t V Z fair bound)
end
namespace Once
variable {Y : Outer (Indexed.paired modes place)} {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {n m : ℕ} (once : FewAlg Y.make n Any)
  (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
  {S : CommitAndProve.Oracle 256 → (Indexed.directLinks part Fits (serving Y part provider) place key).Simulator Unit} {ζ}
  (hidden : HidesBy l (tagged key Valid' IsVerdict' Admits' place) (Indexed.directLinks part Fits (serving Y part provider) place key).argument (renewing links N turns) (S · |>.linked) ζ)
include once pastes hidden
theorem aheadBy (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any) : let O := ahead Y part Fits provider key index
    HidesBy l (relation key Valid IsVerdict Admits).withLinks O.linking.argument (renewing links N turns) (fun f => (O.simulator (Indexed.simulator _ part Fits _ key index (S f))).linked)
      fun q => ζ (q + (n + 2 * (n + m)) + turns * each + first) + stuckAt l + stuckAt l :=
  CommitKeys.hidesBy (O := ahead Y part Fits provider key index) (fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩)
    (FewAlg.bind once (fun x _ => ⟨fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl)
    (Indexed.hidesBy valid verdict admits hidden short)
theorem lateBy (tag : Tag) (short : (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any) : let O := late Y part Fits provider key
    HidesBy l (relation key Valid IsVerdict Admits).withLinks O.linking.argument (renewing links N turns) (fun f => (O.simulator (Late.simulator _ part Fits _ key (S f))).linked)
      fun q => ζ (q + (n + 2 * (n + m)) + turns * (each + first)) + stuckAt l + stuckAt l :=
  CommitKeys.hidesBy (O := late Y part Fits provider key) (fun _ => ⟨Late.Proof.namesBy (X := Y.inner) (part := part) Fits _ key endRule, rfl⟩)
    (FewAlg.bind once (fun x _ => ⟨fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl)
    (Late.hidesBy valid verdict admits hidden tag short)
end Once
end
namespace Kits
section
variable {K : Kits} {Key : Type} {first each turns links N : ℕ}
open Indexed.Proof in
theorem Seals.hidesBy {X : K.Seals} {provider : K.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)} {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
    (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : CommitAndProve.Oracle 256 → (Kits.linking provider (X.names key)).Simulator Unit} {ζ} (below : HidesBy l R.withLinks (Kits.linking provider (X.names key)).argument (renewing links N turns) (S · |>.linked) ζ) :
    HidesBy l R'.withLinks (X.linking provider key index).argument (renewing links N turns) (fun f => (X.simulator provider key index (S f)).linked) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have ideal f : idealExp R'.withLinks (X.linking provider key index).argument (X.simulator provider key index (S f)).linked model guard V Z =
      idealExp R'.withLinks (X.linkingBy provider key index plainly).argument (X.simulator provider key index (S f)).linked model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]
  exact Below.ruled (fun h e => Seals.Proof.real_same (provider := provider) (key := key) brief brief' e.symm model guard V Z) (HidesBy.wraps (X := Seals.Proof.wraps provider key brief turns) (Seals.Proof.carries brief same) (fun f => Seals.Proof.simulates brief (S f)) below model guard t V Z fair bound)
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)}
theorem Outers.hidesBy {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
    {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {S : CommitAndProve.Oracle 256 → (Kits.linking (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ} (hidden : HidesBy l R.withLinks (Kits.linking (Y.serving provider) (Y.seals.names key)).argument (renewing links N turns) (S · |>.linked) ζ) : let O := Y.ahead provider key index
    HidesBy l R'.withLinks O.linking.argument (renewing links N turns) (fun f => (O.simulator (Y.seals.simulator _ key index (S f))).linked) fun q => ζ (q + (n + 2 * m) + turns * each + first) + stuckAt l + stuckAt l :=
  CommitKeys.hidesBy (O := Y.ahead provider key index) (fun f => ⟨_, Outers.Proof.index_run f⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (Seals.hidesBy (X := Y.seals) (key := key) same short hidden)
end
namespace Steps
open Keyed.Proof.Sound Indexed.Proof
open Seals.ByKit (budget budgetBelow)
variable {K : Kits} {T : K.Steps} {Key : Type} {first each turns : ℕ} {links N : K.Kit → ℕ}
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)} {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
theorem sealedBy (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : CommitAndProve.Oracle 256 → (Kits.byKit provider (X.names key)).Simulator Unit} {ζ} (hidden : HidesBy l R.withLinks (below T X provider key) (budgetBelow X key turns links N) (fun f => (T.under (S f)).linked _) ζ) :
    HidesBy l R'.withLinks (above T X provider key index endRule) (budget key turns links N) (fun f => (T.atop (X.simulatorByKit provider key index (S f))).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have c := Seals.ByKit.carries (provider := provider) (key := key) (turns := turns) (links := links) (N := N) brief same; let m f := Seals.ByKit.simulates (provider := provider) (key := key) (turns := turns) brief (S f)
  have near := HidesBy.wraps (X := wraps T provider key brief turns) (S := fun f => (T.under (S f)).linked _) (S' := fun f => (T.atop (X.simulatorByKit provider key index (S f))).linked _) ⟨c.1, c.2, c.3, c.4⟩ (fun f => ⟨(m f).state, (m f).start, (m f).answer, fun held p s x shown => by have := (m f).prove held p s x shown; obtain ⟨name, _ | r⟩ := x <;> cases shown <;> exact this⟩) hidden model guard t V Z fair bound
  have ideal f : idealExp R'.withLinks (above T X provider key index endRule) ((T.atop (X.simulatorByKit provider key index (S f))).linked _) model guard V Z =
      idealExp R'.withLinks (above T X provider key index plainly) ((T.atop (X.simulatorByKit provider key index (S f))).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]; exact Below.ruled (fun h e => real_same (T := T) (provider := provider) (key := key) brief brief' e.symm model guard V Z) near
end
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)}
theorem hidesBy {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
    {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {S : CommitAndProve.Oracle 256 → (Kits.byKit (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ} (hidden : HidesBy l R.withLinks (below T Y.seals (Y.serving provider) key) (budgetBelow Y.seals key turns links N) (fun f => (T.under (S f)).linked _) ζ) (E) :
    HidesBy l R'.withLinks (top T Y provider key index) (budget key turns links N) (fun f => (T.named Y provider key index E ((Y.ahead provider key index).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit _ key index (S f)))).simulator.linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + stuckAt l + stuckAt l := by
  have k := CommitKeys.ByKey.hidesBy (O := T.ahead Y provider key index) (check := Y.checkLinkAt) (fun f => ⟨_, (Outers.Proof.index_run (X := Y.seals) (provider := Y.serving provider) (key := key) (index := index) f :)⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedBy (X := Y.seals) (key := key) same short hidden)
  have e : (T.ahead Y provider key index).opening = (Y.ahead provider key index).opening := funext fun ⟨_, ⟨_, _⟩, _, _⟩ => rfl
  unfold CommitKeys.simulatorByKey at k; rw [e] at k
  exact k
variable {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {budget} {model safeguards}
def ownSimulates (E S) : (relays T Y provider key index).Simulates ((T.named Y provider key index E S).simulator.linked _) ((T.ownNamed Y provider key index model safeguards S).simulator.linked _) := by
  refine ⟨(Outers.Own.ByKit.simulates S).state, ?_, fun _ _ _ => ?_, fun _ _ x shown => ?_⟩
  · simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp]
    exact (PMF.map_comp ..).trans (congrArg (PMF.map · S.start) (funext fun o => by cases o <;> rfl))
  · simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp]; rfl
  · obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp] <;> first | rfl | exact (PMF.map_comp ..).trans rfl
theorem ownBy {E} {S : CommitAndProve.Oracle 256 → _} {ζ} (below : HidesBy l R (top T Y provider key index) budget (fun f => (T.named Y provider key index E (S f)).simulator.linked _) ζ) :
    HidesBy l R (ownTop T Y provider key index) budget (fun f => (T.ownNamed Y provider key index model safeguards (S f)).simulator.linked _) ζ := HidesBy.relays (fun f => ⟨_, runs f⟩) (fun f => ownSimulates E (S f)) below
attribute [local irreducible] HidesBy in
theorem ownWith_hidesBy {E S₀} {S : CommitAndProve.Oracle 256 → (Outers.Own.linksBelow Y provider key index).Simulator Unit} {ζ} (below : HidesBy l R (top T Y provider key index) budget (fun f => (T.named Y provider key index E (S f)).simulator.linked _) ζ) :
    HidesBy l R ((T.ownNamed Y provider key index model safeguards S₀).linking.argument fun name => (key name).1.1) budget (fun f => (T.ownWith Y provider key index model safeguards S₀ (S f)).linked fun name => (key name).1.1) ζ := by
  have k := ownBy (model := model) (safeguards := safeguards) below
  exact k
end Steps
end Kits
end KL.Keyed
