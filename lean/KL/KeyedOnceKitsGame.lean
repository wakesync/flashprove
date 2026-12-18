-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsGame.lean: binding and soundness for kits under commit keys, from one game over all rooms, tags and seals, after the honest indexers. After KL/KeyedKitsSound and KL/KeyedKitsSealedSound. -/
import KL.KeyedOnceKitsCounts
import KL.OnceTwins
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits.Outers
variable {K : Kits} (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
open Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
variable (takes : ∀ kit : K.Kit, (Bool → Paths.Indexed Y.Tag) → Check Unit)
abbrev Named (kit : K.Kit) : Type := (Y.Mode kit × Y.Tag) × Bytes
/-- A one-time file under any seals that are taken, or all checks of a request. -/
def answer (kit : K.Kit) (c : Commitment × Commitment) : ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit) → Det Said
  | .inl (seals, b, file) => (takes kit seals >>= fun _ => bif b then Paths.Once.perhaps ((Y.outer kit).keys seals).2 (K.part kit) (K.modes kit).randomString c.2 (some file)
      else Paths.Once.perhaps ((Y.outer kit).keys seals).1 (K.modes kit).model (K.modes kit).randomString c.1 (some file)).run >>= fun r => pure ([([], r.isSome)], [])
  | .inr x => let P := (Indexed.paired (K.modes kit) (Y.place kit)).at x.mode.1
    P.thenAll ((Y.outer kit).batch (c.1, x.files.safeguardCommitment) (x.mode.1, x.mode.2, x.files, x.links)) false [x.prompt] x.output x.files (OwnSlot.padded P.slots x.evidence)
variable (e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)) (e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit))
  (Valid : ∀ kit, Y.Named kit → K.Weights kit → List Token → List Token → Prop) (IsVerdict : ∀ kit, Y.Named kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop)
/-- **One game over all kits**, at the digests that a kit reads. -/
def GameAt {C P : Type} (under : C → K.Kit → Commitment × Commitment) (pre : Det P) (ε : ℕ → ℝ≥0∞) : Prop := GameOn pre (fun c (x : Σ kit, _ ⊕ Asked (Y.Named kit)) => (Y.answer takes x.1 (under c x.1) x.2).underRule endRule)
  (fun c log x => lost (e x.1) (e' x.1) (Valid x.1) (IsVerdict x.1) (under c x.1) log (x.2.map (·.2) id)) ε
variable {Y provider key index takes e e' Valid IsVerdict}
namespace Proof
variable {h : Hash} {keys : Held K} {sealed : K.Kit → Sealed} {proof : K.Kit → Bytes}
theorem alone_yes {kit c seals b file} (taken : Check.at h (takes kit seals) = some ()) (yes : Check.at h (bif b then Paths.Once.perhaps ((Y.outer kit).keys seals).2 (K.part kit) (K.modes kit).randomString c.2 (some file)
    else Paths.Once.perhaps ((Y.outer kit).keys seals).1 (K.modes kit).model (K.modes kit).randomString c.1 (some file)) = some ()) : ([], true) ∈ ((Y.answer takes kit c (.inl (seals, b, file))).evaluate h).1 := by
  rw [answer, evaluate_bind, evaluate_pure]
  exact List.mem_singleton.2 (congrArg _ (isSome_unit.2 ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, taken, yes⟩))).symm)
theorem lastStep_at {keys vk model safeguard request} : ∀ {π}, lastStep Y h keys vk model safeguard (some request) π = true → let kit := vk.1.1.1
    Once.Proof.lastStep (K.part kit) h (keys.1 kit, keys.2 kit) (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 vk.1.2) (model kit) (safeguard kit) (some request) (Kits.Proof.narrow kit π) = true
  | .inr (none, _), yes => yes
  | .inr (some _, _), yes => let ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes; Bool.and_eq_true_iff.2 ⟨isSome_unit.2 (at_forM.1 (isSome_unit.1 a) _ (List.mem_finRange _)), b⟩
/-- A wrong request that passes under honest seals is a loss in the game. -/
theorem asked_bad {kit} (has : (K.modes kit).safeguard = some (K.part kit)) {seals} {model safeguard : Sealed × Bytes} {log} {mode tag own scoreClass} {r : Request} {π}
    (packed : let Z := Y.outer kit; let all := Z.pack mode own seals; Z.own mode all = own ∧ Z.once mode all = Z.keys seals ∧ Check.at h (Z.take mode all) = some ())
    (once : Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString ((Y.outer kit).keys seals).1 model.1 model.2) = some () ∧ Check.at h (Once.checkUnder (K.part kit) (K.modes kit).randomString ((Y.outer kit).keys seals).2 safeguard.1 safeguard.2) = some ())
    (taken : Check.at h ((Y.outer kit).inner.take (mode, tag) own) = some ())
    (last : Once.Proof.lastStep (K.part kit) h ((Y.outer kit).keys seals) (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (mode, tag) own scoreClass) model.1 safeguard.1 (some r) π = true) :
    let named : Y.Named kit := ((mode, tag), (Y.outer kit).pack mode own seals)
    (¬∃ w ∈ e kit model.1.1 log, ∃ s ∈ e' kit safeguard.1.1 log, Valid kit named w (scoreClass :: r.words) r.reply ∧ ∀ bits ∈ r.bits, IsVerdict kit named w s (scoreClass :: r.words) r.reply bits) →
    let x := askedOf (named, scoreClass) model safeguard r (Sound.given π); bad (e kit) (e' kit) (Valid kit) (IsVerdict kit) (model.1.1, safeguard.1.1) log (.inr x) ((Y.answer takes kit (model.1.1, safeguard.1.1) (.inr x)).evaluate h) := by
  intro named wrong
  obtain _ | ⟨link, proof⟩ := π; · cases last
  obtain ⟨linked, last⟩ := Once.Proof.lastStep_iff.1 last
  obtain ⟨a, packs, took⟩ := packed
  obtain ⟨-, outcome, batch, client, bitChecked⟩ := Indexed.Proof.request_iff.1 last
  have full := Once.Proof.batch_eq has (mode := (mode, tag)) packs once linked ⟨by rw [a]; exact taken, took⟩ proof proof.client
  rw [a] at full; replace full := full.trans batch
  refine ⟨⟨(thenAll_yes h (.head _)).2 (isSome_unit.2 (Option.bind_eq_some_iff.2 ⟨_, full, client⟩)), rfl⟩, fun ⟨w, a, s, b, valid, right⟩ => wrong ⟨w, a, s, b, valid, fun bits shown => right bits ((OwnSlot.padded_read h _).symm.trans ?_)⟩⟩
  obtain ⟨verdicts, read, looked⟩ := bitChecked bits shown
  exact Option.bind_eq_some_iff.2 ⟨verdicts, Option.bind_eq_some_iff.2 ⟨_, full, read⟩, looked⟩
theorem making_eq (h kit) : Y.make.evaluate h kit = (Y.outer kit).make.evaluate h := congrFun (DeterministicOracleAlgorithm.evaluate_each ..) kit
end Proof
variable {model safeguards} {ε : ℕ → ℝ≥0∞} (joins : K.Joins e e' model safeguards) (honest : Y.Honest takes)
  (game : Y.GameAt takes e e' Valid IsVerdict K.under ((Once.both index Y.make).underRule endRule) ε)
include joins honest game
theorem members : let O := Y.ahead provider key index; let A := O.linking.argument; let E := O.linking.extractor (O.extractor (Y.seals.extractor _ key index model safeguards))
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine Indexed.Proof.cheats_of Proof.index_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · let pick (c : ((K.Kit → Sealed) × (K.Kit → Sealed) × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog) : K.Kit := Classical.epsilon fun kit => e kit (c.1.1 0).1 c.2 = none
    refine (GameOn.rare game (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (fun c => Kits.Proof.told c.1 c.2.1) fun c x => ⟨pick c, .inl (c.1.2.2.1.2 (pick c), false, (c.1.1 (pick c)).2 ++ x (pick c))⟩).sub fun hash z ⟨m, yes, no⟩ => ⟨?_, ?_⟩
    · have k := Proof.model_iff.1 (isSome_unit.1 yes) (pick z.1)
      rw [evaluate_underRule]; refine Proof.alone_yes (by rw [m, Once.Proof.both_eq]; dsimp only; rw [Proof.making_eq]; exact (honest ..).2) ?_
      have := Once.Proof.loneFile k.2; rwa [k.1] at this
    refine Classical.epsilon_spec (p := fun kit => e kit (z.1.1.1 0).1 z.1.2 = none) (not_forall_not.1 fun all => ?_)
    obtain ⟨w, u, -⟩ := joins.allWeights _ _ all
    cases u.symm.trans no
  · let pick (c : ((K.Kit → Sealed) × (K.Kit → Sealed) × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog) : K.Kit := Classical.epsilon fun kit => e' kit (c.1.2.1 (K.leader kit)).1 c.2 = none
    refine (GameOn.rare game (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (fun c => Kits.Proof.told c.1 c.2.1) fun c x => ⟨pick c, .inl (c.1.2.2.1.2 (pick c), true, (c.1.2.1 (pick c)).2 ++ x (pick c))⟩).sub fun hash z ⟨m, yes, no⟩ => ⟨?_, ?_⟩
    · have k := Proof.safeguards_iff.1 (isSome_unit.1 yes) (pick z.1)
      rw [evaluate_underRule]; refine Proof.alone_yes (by rw [m, Once.Proof.both_eq]; dsimp only; rw [Proof.making_eq]; exact (honest ..).2) ?_
      have := Once.Proof.loneFile k.2; rwa [k.1] at this
    refine Classical.epsilon_spec (p := fun kit => e' kit (z.1.1.2.1 (K.leader kit)).1 z.1.2 = none) (not_forall_not.1 fun all => ?_)
    obtain ⟨w, u, -⟩ := joins.allSafeguards (fun j => (z.1.1.2.1 (K.keeper j)).1) _ all
    cases u.symm.trans no
attribute [local irreducible] Proof.lastStep Once.Proof.lastStep
omit honest game in
/-- All seals are taken, all checks pass and the request is wrong: a loss in the game. -/
theorem rarely_wrong (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {P D St Answer : Type} {pre : Det P} (game : Y.GameAt takes e e' Valid IsVerdict K.under pre ε)
    {committer : P → OracleAlgorithm 256 (D × St)} {prover : D × St → OracleAlgorithm 256 Answer} {a b : ℕ} (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
    (cm cm' : D × St → K.Kit → Sealed) (brought : D × St → Answer → (Y.Tag × Bytes) × Y.Made)
    (told : Answer → Key × ((K.Kit → Bytes) × (K.Kit → Bytes)) × Option Request × (Kits.Proof.Links K ⊕ (Option (Kits.Proof.Links K) × Keyed.Proof)))
    {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits}
    (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m.1.1⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m.1.1⟩ w s x y v)
    {event : Hash → Set (((D × St) × QueryLog) × Answer)} (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; let y := brought z.1.1 z.2; let x := told z.2; let mode := (key x.1).1.2; let Z := Y.outer (key x.1).1.1
      let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (y.2 kit)).1, fun kit => ((Y.outer kit).keys (y.2 kit)).2); let all := Z.pack mode y.1.2 (y.2 (key x.1).1.1); let c := Kits.Proof.told (cm z.1.1) (cm' z.1.1)
      ((∀ kit, Check.at h (takes kit (y.2 kit)) = some ()) ∧ Check.at h (Z.inner.take (mode, y.1.1) y.1.2) = some () ∧ Z.own mode all = y.1.2 ∧ Z.once mode all = Z.keys (y.2 (key x.1).1.1) ∧ Check.at h (Z.take mode all) = some ()) ∧
      ((Check.at h (checkModel keys.1 (cm z.1.1) x.2.1.1) = some () ∧ Check.at h (checkSafeguards keys.2 (cm' z.1.1) x.2.1.2) = some ()) ∧ Proof.lastStep Y h keys (key x.1, y.1) (cm z.1.1) (cm' z.1.1) x.2.2.1 x.2.2.2 = true) ∧
      ¬∃ w ∈ model c.1 z.1.2, ∃ s ∈ safeguards c.2 z.1.2, (relation key Holds Tells Admits).withLinks.holds x.1 w s x.2.2.1) :
    ∫⁻ hash, prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) (event hash) ∂uniformRandomOracle ≤ ε (a + b) := by
  let Fails (c : (D × St) × QueryLog) (y : K.Kit × Bool) : Prop := bif y.2 then e' y.1 (cm' c.1 (K.leader y.1)).1 c.2 = none else e y.1 (cm c.1 0).1 c.2 = none
  let sent (c : (D × St) × QueryLog) (z : Answer) : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit) := let x := told z; let u := brought c.1 z
    if ∃ y, Fails c y then let y := Classical.epsilon (Fails c); ⟨y.1, .inl (u.2 y.1, y.2, bif y.2 then (cm' c.1 y.1).2 ++ x.2.1.2 y.1 else (cm c.1 y.1).2 ++ x.2.1.1 y.1)⟩ else let kit := (key x.1).1.1
      ⟨kit, .inr (askedOf ((((key x.1).1.2, u.1.1), (Y.outer kit).pack (key x.1).1.2 u.1.2 (u.2 kit)), (key x.1).2) (cm c.1 kit, x.2.1.1 kit) (cm' c.1 kit, x.2.1.2 kit) (x.2.2.1.getD ⟨[], [], none⟩) (Sound.given (Kits.Proof.narrow kit x.2.2.2)))⟩
  refine (GameOn.rare game few few' (fun c => Kits.Proof.told (cm c) (cm' c)) sent).sub fun hash ⟨c, z⟩ m => ?_
  obtain ⟨⟨ok, taken, packed⟩, ⟨⟨once, once'⟩, last⟩, wrong⟩ := sub hash _ m
  replace once := Proof.model_iff.1 once; replace once' := Proof.safeguards_iff.1 once'
  simp only [evaluate_underRule]
  generalize HashRule.on endRule hash = h at ok taken packed once once' last
  let Lost (x : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit)) := let d := K.under (Kits.Proof.told (cm c.1) (cm' c.1)) x.1
    lost (e x.1) (e' x.1) (Valid x.1) (IsVerdict x.1) d c.2 (x.2.map (·.2) id) ((Y.answer takes x.1 d x.2).evaluate h)
  change Lost (sent c z)
  by_cases some : ∃ y, Fails c y
  · refine (congrArg Lost (if_pos some)).mpr ?_
    have no := Classical.epsilon_spec some
    dsimp only
    generalize Classical.epsilon (Fails c) = y at no
    obtain ⟨kit, _ | _⟩ := y
    · exact ⟨Proof.alone_yes (ok kit) (by have := Once.Proof.loneFile (once kit).2; rwa [(once kit).1] at this), no⟩
    · exact ⟨Proof.alone_yes (ok kit) (by have := Once.Proof.loneFile (once' kit).2; rwa [(once' kit).1] at this), no⟩
  obtain ⟨w, u, all⟩ := joins.allWeights (cm c.1 0).1 c.2 fun kit no => some ⟨(kit, false), no⟩
  obtain ⟨s, v, all'⟩ := joins.allSafeguards (fun j => (cm' c.1 (K.keeper j)).1) c.2 fun kit no => some ⟨(kit, true), no⟩
  refine (congrArg Lost (if_neg some)).mpr ?_
  dsimp only at taken packed once once' last wrong ⊢
  generalize told z = x at taken packed once once' last wrong ⊢
  obtain ⟨name, ⟨π, π'⟩, _ | r, proof⟩ := x; · exact (wrong ⟨w, u, s, v, nofun⟩).elim
  let kit := (key name).1.1
  have k := Proof.asked_bad (takes := takes) (e := e) (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) (log := c.2) (seals := (brought c.1 z).2 kit) (r := r) (π := Kits.Proof.narrow kit proof) (scoreClass := (key name).2) (has kit) (model := (cm c.1 kit, π kit)) (safeguard := (cm' c.1 kit, π' kit)) packed ⟨(once kit).2, (once' kit).2⟩ taken (Proof.lastStep_at last) fun ⟨w', a', s', b', x, y⟩ => by
    dsimp only at a' b'; rw [(once kit).1, all] at a'; rw [(once' kit).1] at b'; cases a'; cases b'.symm.trans (all' kit)
    exact wrong ⟨w, u, s, v, by rintro _ ⟨⟩; exact ⟨valid _ _ _ _ _ x, fun bits m => right _ _ _ _ _ _ _ (y bits m)⟩⟩
  dsimp only at k; rw [(once kit).1, (once' kit).1] at k; exact k
variable (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : Y.seals.Place → List ClientRequest → Prop}
  (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m.1.1⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m.1.1⟩ w s x y v)
include has valid right
/-- **Soundness with links, under the indexer's seals.** -/
theorem soundness (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ()) :
    let O := Y.ahead provider key index; Soundness (relation key Holds Tells Admits).withLinks O.linking.argument (O.linking.extractor (O.extractor (Y.seals.extractor _ key index model safeguards))) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of Proof.index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (Proof.run_verify ..)) fun a b St committer prover few few' => ?_
  refine rarely_wrong (key := key) joins has game (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (fun c x => (((c.2.2.1.1 x.1).tag, (c.2.2.1.1 x.1).sealed), c.2.2.1.2)) id (Admits := Admits) valid right ?_
  rintro hash ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨m, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
  have ok kit : (Y.outer kit).Honest _ (Y.make.evaluate (endRule.on hash) kit) ∧ Check.at _ (takes kit (Y.make.evaluate (endRule.on hash) kit)) = some () := Proof.making_eq (Y := Y) _ kit ▸ honest _ kit
  exact ⟨⟨(ok · |>.2), taken _ name, (ok _).1.own (_, _) _ (taken _ name)⟩, yes, wrong⟩
omit joins honest game has valid right
variable (Y provider key index takes) in
/-- **Steps 5 and 7 under seals that the provider brings**: tag and seal of the batch's index, and those of all commit proofs. All are checked, and then stand in the keys. -/
def acceptsUnderSeals (model safeguard : K.Kit → Sealed) (x : ((Y.Tag × Bytes) × Y.Made) × Key × ((K.Kit → Bytes) × (K.Kit → Bytes)) × Option Request × (Kits.Proof.Links K ⊕ (Option (Kits.Proof.Links K) × Keyed.Proof))) : OracleAlgorithm 256 Bool :=
  (decides ((Y.outer (key x.2.1).1.1).inner.take ((key x.2.1).1.2, x.1.1.1) x.1.1.2 >>= fun _ => K.forAll fun kit => takes kit (x.1.2 kit))).bind fun taken =>
    ((Y.ahead provider key index).linking.argument.acceptsAll (Proof.allKeys Y provider key index (fun _ => ⟨x.1.1.1, x.1.1.2, default, [], default⟩, x.1.2)) model safeguard x.2).bind fun yes => .pure (taken && yes)
theorem run_underSeals (hash model safeguard x) : let h := endRule.on hash; let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (x.1.2 kit)).1, fun kit => ((Y.outer kit).keys (x.1.2 kit)).2)
    (acceptsUnderSeals Y provider key index takes model safeguard x).run hash = PMF.pure (decide ((Check.at h ((Y.outer (key x.2.1).1.1).inner.take ((key x.2.1).1.2, x.1.1.1) x.1.1.2) = some () ∧ ∀ kit, Check.at h (takes kit (x.1.2 kit)) = some ()) ∧
      (Check.at h (checkModel keys.1 model x.2.2.1.1) = some () ∧ Check.at h (checkSafeguards keys.2 safeguard x.2.2.1.2) = some ()) ∧ Proof.lastStep Y h keys (key x.2.1, x.1.1) model safeguard x.2.2.2.1 x.2.2.2.2 = true)) := by
  rw [acceptsUnderSeals, CommitAndProve.run_bind, run_decides, PMF.pure_bind, CommitAndProve.run_bind]
  erw [run_acceptsAll hash (run_decides ..) (run_decides ..) (Proof.run_verify ..), PMF.pure_bind]
  refine congrArg PMF.pure (Bool.eq_iff_iff.2 ?_)
  simp only [decide_eq_true_iff, Bool.and_eq_true, isSome_unit, Check.at_bind, Option.bind_eq_some_iff, forAll, at_forM, List.mem_finRange, forall_true_left]
  exact and_congr ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩ .rfl
include joins game has valid right
/-- **Soundness under any seals that pass.** The cheater sees the indexer's keys and names tags and seals last. -/
theorem soundUnderSeals (packs : ∀ h kit mode sealed made, let Z := Y.outer kit; Check.at h (Z.inner.take mode sealed) = some () → Check.at h (takes kit made) = some () →
      let all := Z.pack mode.1 sealed made; Z.own mode.1 all = sealed ∧ Z.once mode.1 all = Z.keys made ∧ Check.at h (Z.take mode.1 all) = some ()) : let O := Y.ahead provider key index
    CheatsAtMost O.linking.argument (O.linking.extractor (O.extractor (Y.seals.extractor _ key index model safeguards))) (fun _ => acceptsUnderSeals Y provider key index takes)
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', (relation key Holds Tells Admits).withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of Proof.index_eq (fun hash _ _ _ _ => run_underSeals ..) fun a b St committer prover few few' => ?_
  refine rarely_wrong (key := key) joins has game (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (fun _ x => x.1) (·.2) (Admits := Admits) valid right ?_
  rintro hash ⟨c, x⟩ ⟨-, yes, wrong⟩
  obtain ⟨⟨a, b⟩, yes⟩ := of_decide_eq_true yes
  exact ⟨⟨b, a, packs _ _ (_, _) _ _ a (b _)⟩, yes, wrong⟩
end Kits.Outers
namespace Beside
open KL.Final KL.Klv Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
variable {J : Final.Beside} {Key : Type}
variable [Lifetime] (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce J.sets) (room : Key → Σ kit, (J.sets kit).Room)
include rooms formed
/-- The indexers' queries: few, none in a search for work, and those of the indexers of rooms and kits. -/
theorem Proof.indexingOnce : let pre := Once.both (index J room) (outers J).make; let f := Sets.Keyed.Proof.each J.sets
    (FewAlg pre (2 ^ 54 + 2 ^ 47) Any ∧ pre.underRule endRule = pre) ∧ ∃ (made : List (Final.Keyed.Proof.Seat f)) (once : List (Σ kit, (J.sets kit).Room)), (made.length ≤ 32 ∧ once.length ≤ 32) ∧
    ∀ h, Compiler.asks h pre = (made.flatMap fun m => Compiler.asks h ((f m.1).sealing.make m.2)) ++ once.flatMap fun j => Compiler.asks h (f j).outer.make := by
  obtain ⟨⟨short, plain⟩, made, count, runs⟩ := Keyed.Beside.Proof.indexing rooms formed.1 room
  have kits := fewKits rooms
  refine ⟨⟨Once.Proof.few_both short (make_few formed.2.1 kits), by simp only [Once.both, Once.Proof.ruled_bind, plain, make_plain formed.2.1]; rfl⟩, made, (List.finRange _).map (⟨·, 0⟩), ⟨count, by simpa using kits⟩, fun h => ?_⟩
  rw [Once.Proof.asks_both, runs, List.flatMap_map]; exact congrArg _ (Each.asks ..)
/-- **The one game under all keys**, at any digests that were told. The prover names kit, room, places, tags and seals. -/
theorem gameOnce (kept : Sets.Kept J.sets) {C : Type} (told : C → List Commitment) {t : ℕ} (count : ∀ c, (told c).length ≤ 8 + t) (under : C → (tagged J).Kit → Commitment × Commitment) (among : ∀ c i, (under c i).1 ∈ told c ∧ (under c i).2 ∈ told c) :
    (outers J).GameAt (onceTakes J) (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) (fun kit m w => ((J.sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1))
      (fun kit m w s => ((J.sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1)) under ((Once.both (index J room) (outers J).make).underRule endRule)
      fun q => Rooted.Proof.rest q + collisionErrorAt (10 + 1 + t) (q + 2 ^ 55) := by
  obtain ⟨⟨short, plain⟩, made, once, ⟨few, few'⟩, runs⟩ := Proof.indexingOnce rooms formed room
  rw [plain]
  let f := Sets.Keyed.Proof.each J.sets; have kin := Sets.Once.Proof.kin kept formed
  have c (m : Final.Keyed.Proof.Seat f) := Final.Proof.checked (f m.1).accepted
  obtain ⟨wide, front, fronts, e, R⟩ := Final.Once.Proof.roster kin fun j => (Final.Proof.checked (f j).accepted).1.count.1
  obtain ⟨_, K⟩ := kin.seats
  let some' (j) : Final.Keyed.Proof.Seat f := ⟨j, (Final.Proof.facts (f j)).2.1.some⟩
  have g := memberGame told count short R (fun _ _ _ => trivial) (fun c q => under c q.1.1.1.1) (fun c _ => among c _) Final.Proof.rare (fields := 1) (Q := Final.Once.Proof.asked) (fun _ => le_rfl)
    (fun q _ _ _ => (Final.Once.Proof.brief kin q).few ..) (fun q d file => ⟨few_le ((Final.Once.Proof.brief kin q).lone d file).1 (by norm_num), few_le ((Final.Once.Proof.brief kin q).lone d file).2 (by norm_num)⟩)
    (fun _ _ => ⟨⟨1, [], le_rfl, le_rfl, rfl⟩, 1, [], le_rfl, le_rfl, rfl⟩)
    (Keyed.Beside.Proof.found (S := fun q : (Final.Keyed.Proof.Seat f × Guarded.Seals) × Tag × Bytes => (Guarded.taggedBy (fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) q.1).tagged front) (m := fun q => (q.1.1.2, q.2.1)) (wide := (wide ·.1.1))
      fun q => ((c q.1.1).1.onceTagged _).pointed (kin.formed _).free (kin.formed _).none)
    (extra := up (96 / 2 ^ 140)) fun h H good bad logged => by
      have one {frame r} := R.sample_le (e := up (1 / 2 ^ 140)) (fun i s k m => by rcases s with _ | b; exacts [by cases m; exact le_rfl, by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact le_rfl]) good bad (frame := frame) (root := r)
      rw [runs, logged_append] at logged; rw [runs, List.map_append, List.sum_append, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine (add_le_add (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun m mm => Final.Keyed.Proof.paysIndex (kin.formed _) _ (fun _ => Family.weight_silent _ _ H) (fun _ => one) fun y hy => logged.1 y (List.mem_flatMap.2 ⟨m, mm, hy⟩)))
        (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun j mm => Final.Once.Proof.paysOnce (K.formed (some' j)) _ (fun _ => Family.weight_silent _ _ H) (fun _ _ _ => one) fun y hy => logged.2 y (List.mem_flatMap.2 ⟨j, mm, hy⟩)))).trans ?_
      rw [List.length_map, List.length_map, nsmul_eq_mul, nsmul_eq_mul, show up (96 / 2 ^ 140) = 32 * up (1 / 2 ^ 140) + 32 * (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) by simp [up, div_eq_mul_inv]; ring]
      gcongr; exacts [mod_cast few, mod_cast few']
  refine ((GameOn.ruled g).worse (fun x => x.2.elim (fun y => (((some' ⟨x.1, 0⟩, fun b => ((y.1 b).tag, (y.1 b).sealed)), someTag, []), .inl y.2))
    fun y => (Final.Once.Proof.seat f ⟨⟨x.1, y.mode.1.1.1⟩, (y.mode.1.1.2, y.mode.1.2), y.mode.2, y.files, y.links⟩, .inr { y with mode := () })) ?_).more fun q => Rooted.Proof.summedOnce (le_of_eq (by ring)) (by unfold Final.Once.Proof.asked; omega)
  rintro h d log ⟨kit, ⟨seals, b, file⟩ | ⟨⟨⟨⟨room, places⟩, tag⟩, sealed⟩, p, o, files, links, evidence⟩⟩ <;> simp only [evaluate_underRule] <;> generalize HashRule.on endRule h = h
  · obtain rfl := e ⟨kit, 0⟩
    have yes {x : Check Unit} {y : Check Unit} (m : ([], true) ∈ (((x >>= fun _ => y).run >>= fun r => pure ([([], r.isSome)], []) : Det Said).evaluate h).1) : Check.at h x = some () ∧ Check.at h y = some () := by
      rw [evaluate_bind, evaluate_pure] at m
      exact (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (isSome_unit.1 (congrArg Prod.snd (List.mem_singleton.1 m)).symm))).choose_spec
    have back {S : Type} {K'} {part : Committed ℕ S} {pieces c} (k : Check.at h (AnyFiles.perhapsBy K' part pieces c (some file)) = some ()) : ([], true) ∈ ((aloneBy K' part pieces c file).evaluate h).1 := by
      obtain ⟨_, a, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans k)
      rw [aloneBy, evaluate_bind, evaluate_pure]; exact List.mem_singleton.2 (congrArg _ (congrArg Option.isSome a).symm)
    obtain ⟨_, u, -, v⟩ := Guarded.model_at (S := fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' ⟨kit, 0⟩) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    obtain ⟨_, u', -, v'⟩ := Guarded.guard_at (S := fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' ⟨kit, 0⟩) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    cases b <;> rintro ⟨m, no⟩ <;> obtain ⟨took, passes⟩ := yes m <;> obtain ⟨t, t'⟩ := (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans took)).choose_spec
    exacts [⟨back (Final.Once.Proof.perhaps_of u t v passes), no⟩, ⟨back (Final.Once.Proof.perhaps_of u' t' v' passes), no⟩]
  obtain rfl := e ⟨kit, room⟩
  have k := Final.Once.Proof.batch_at kin (wide := wide) h ((under d kit).1, files.safeguardCommitment) ⟨⟨kit, room⟩, (places, tag), sealed, files, links⟩
  have k' := congrArg (Check.at h) (Rooms.Once.Proof.batch_eq (J.sets kit) (formed.2.1 kit) ((under d kit).1, files.safeguardCommitment) ((⟨room, places⟩, tag), sealed, files, links))
  let M := Guarded.underAll (fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (·.2) wide (f ⟨kit, room⟩).schedules.describe.length (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) (Final.Once.Proof.seat f ⟨⟨kit, room⟩, (places, tag), sealed, files, links⟩)
  have same : ((outers J).answer (onceTakes J) kit (under d kit) (.inr ⟨((⟨room, places⟩, tag), sealed), p, o, files, links, evidence⟩)).evaluate h = (memberAnswer M (under d kit) (.inr ⟨(), p, o, files, links, evidence⟩)).evaluate h :=
    (thenAll_evaluate h).trans (.trans (congrArg (Option.elim · _ _) (k'.trans k.symm)) (thenAll_evaluate (protocol := M.protocol.toProtocol) h).symm)
  intro lost; rw [same] at lost
  exact And.imp_right (mt (Keyed.Beside.Proof.inRoom (J.sets kit) room places)) lost
/-- At the digests of the masters. -/
theorem sealedGameOnce (few : J.guards ≤ 16) (kept : Sets.Kept J.sets) :
    (outers J).GameAt (onceTakes J) (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) (fun kit m w => ((J.sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1))
      (fun kit m w s => ((J.sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1)) (tagged J).under ((Once.both (index J room) (outers J).make).underRule endRule) indexedError := by
  refine GameOn.more (gameOnce rooms formed room kept digests (Keyed.Beside.Proof.digests · |>.1) _ fun c _ => ⟨(Keyed.Beside.Proof.digests c).2.1, (Keyed.Beside.Proof.digests c).2.2 _⟩) fun q => ?_
  rw [indexedError, Rooted.Proof.rest, add_right_comm _ setupError, add_right_comm _ (1 / 2 ^ 250)]
  generalize q + 2 ^ 55 = m; gcongr
  rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr
  exact_mod_cast (show max 5 (10 + 1 + (J.guards - 7)) + 11 ≤ 2 * 16 by omega)
omit room
variable (key : Key → (outers J).seals.Place × ℕ) (provider : J.Made → (tagged J).Provider) (few : J.guards ≤ 16) (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets)
include few one kept
/-- **Commit proofs, requests, and requests under any seals that pass**, at the error of one kit. Reply and verdict are those of the key's room. -/
theorem onceSound : let Y := outers J; let I := index J fun name => ⟨(key name).1.1, (key name).1.2.1⟩; let O := Y.ahead provider key I; let A := O.linking.argument
    let E := O.linking.extractor (O.extractor (Y.seals.extractor _ key I (Sets.extractor J.sets) (safeguardsExtractor J))); let ε a b := indexedError (a + b)
    (CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) ε ∧ CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) ε) ∧
    Soundness (relation J key).withLinks A E ε ∧
    CheatsAtMost A E (fun _ => Y.acceptsUnderSeals provider key I (onceTakes J)) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', (relation J key).withLinks.holds x.2.1 w s x.2.2.2.1) ε :=
  let room name : Σ kit, (J.sets kit).Room := ⟨(key name).1.1, (key name).1.2.1⟩
  have game := sealedGameOnce rooms formed room few kept; have honest := onceHonest formed.2.1
  ⟨Kits.Outers.members (Y := outers J) (taggedJoins one) honest game,
    Kits.Outers.soundness (Y := outers J) (taggedJoins one) honest game (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id)
      fun h name => (index_honest (formedOnce formed).2 room h name (key name).1.2.2).taken,
    Kits.Outers.soundUnderSeals (Y := outers J) (taggedJoins one) game (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) oncePacks⟩
end Beside
end KL.Keyed
