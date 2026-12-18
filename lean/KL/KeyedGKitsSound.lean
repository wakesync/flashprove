-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsSound.lean: soundness with links by kit under commit keys, from the one game of KL/KeyedOnceKitsGame. -/
import KL.KeyedGKitsSteps
import KL.KeyedOnceKitsGame
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits.Outers.ByKit
open Keyed.Proof Keyed.Proof.Sound
variable {K : Kits} (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- The argument with links by kit, under all keys. -/
abbrev linked := ((Y.ahead provider key index).byKey (Y.seals.byKit (Y.serving provider) key index endRule) Y.checkLinkAt).argument fun name => (key name).1.1
/-- What step 7 says, at the group in the key: a link is checked at that kit, a request at the kit of its key. -/
def lastStep (h : Hash) (keys : Held K × Held K) (kit : K.Kit) (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : K.Kit → Sealed) : Option Request → Link ⊕ (Option Link × Keyed.Proof) → Bool
  | none, .inl link => (Check.at h (Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (model kit) (safeguard kit) link.1 link.2)).isSome
  | some request, .inr (none, proof) => (Check.at h (Y.seals.checkAt vk model safeguard request proof)).isSome
  | some request, .inr (some link, proof) => let now := Seals.onLink (model, safeguard) fun _ => link.1
      (Check.at h (Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (model kit) (safeguard kit) link.1 link.2)).isSome && (Check.at h (Y.seals.checkAt vk now.1 now.2 request proof)).isSome
  | _, _ => false
/-- The keys, from the indexes of batches and of commit proofs. -/
def allKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (linked Y provider key index).Keys :=
  ((Y.ahead provider key index).keys (Seals.Proof.keys Y.seals _ key index endRule made.1) (Y.keysOf made.2)).withGroups fun name => (key name).1.1
variable {Y provider key index}
theorem run_verify (hash : Hash) (keys kit vk) (model safeguard : K.Kit → Sealed) : ∀ request proof, ((linked Y provider key index).verify ((keys, kit), vk) model safeguard request proof).run hash =
    PMF.pure (lastStep Y (endRule.on hash) (fun kit => (keys.1.2 kit).1, fun kit => (keys.2.2 kit).1) kit vk model safeguard request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
theorem index_eq : (linked Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key index made)) := by
  simp only [LinkingByKey.argument, CommitKeys.argument, Seals.argumentBy, ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem lastStep_at {h keys} {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {model safeguard request} : ∀ {π}, lastStep Y h keys vk.1.1.1 vk model safeguard (some request) π = true → let kit := vk.1.1.1
    Once.Proof.lastStep (K.part kit) h (keys.1 kit, keys.2 kit) (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 vk.1.2) (model kit) (safeguard kit) (some request) π = true
  | .inr (none, _), yes | .inr (some _, _), yes => yes
open Keyed.Proof.OneGame
variable {takes : K.Kit → (Bool → Paths.Indexed Y.Tag) → Check Unit} {e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)} {e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit)}
  {Valid : ∀ kit, Y.Named kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Named kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
  {model safeguards} {ε : ℕ → ℝ≥0∞} (joins : K.Joins e e' model safeguards) (honest : Y.Honest takes) (game : Y.GameAt takes e e' Valid IsVerdict K.under ((Once.both index Y.make).underRule endRule) ε)
attribute [local irreducible] lastStep Once.Proof.lastStep
include joins
/-- All seals are taken, all checks pass and the request is wrong: a loss in the game. -/
theorem rarely_wrong (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {P D St Answer : Type} {pre : Det P} (game : Y.GameAt takes e e' Valid IsVerdict K.under pre ε)
    {committer : P → OracleAlgorithm 256 (D × St)} {prover : D × St → OracleAlgorithm 256 Answer} {a b : ℕ} (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
    (cm cm' : D × St → K.Kit → Sealed) (brought : D × St → Answer → (Y.Tag × Bytes) × Y.Made)
    (told : Answer → Key × ((K.Kit → Bytes) × (K.Kit → Bytes)) × Option Request × (Link ⊕ (Option Link × Keyed.Proof)))
    {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits}
    (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m.1.1⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m.1.1⟩ w s x y v)
    {event : Hash → Set (((D × St) × QueryLog) × Answer)} (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; let y := brought z.1.1 z.2; let x := told z.2; let mode := (key x.1).1.2; let Z := Y.outer (key x.1).1.1
      let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (y.2 kit)).1, fun kit => ((Y.outer kit).keys (y.2 kit)).2); let all := Z.pack mode y.1.2 (y.2 (key x.1).1.1); let c := Kits.Proof.told (cm z.1.1) (cm' z.1.1)
      ((∀ kit, Check.at h (takes kit (y.2 kit)) = some ()) ∧ Check.at h (Z.inner.take (mode, y.1.1) y.1.2) = some () ∧ Z.own mode all = y.1.2 ∧ Z.once mode all = Z.keys (y.2 (key x.1).1.1) ∧ Check.at h (Z.take mode all) = some ()) ∧
      ((Check.at h (checkModel keys.1 (cm z.1.1) x.2.1.1) = some () ∧ Check.at h (checkSafeguards keys.2 (cm' z.1.1) x.2.1.2) = some ()) ∧ lastStep Y h keys (key x.1).1.1 (key x.1, y.1) (cm z.1.1) (cm' z.1.1) x.2.2.1 x.2.2.2 = true) ∧
      ¬∃ w ∈ model c.1 z.1.2, ∃ s ∈ safeguards c.2 z.1.2, (relation key Holds Tells Admits).withLinks.holds x.1 w s x.2.2.1) :
    ∫⁻ hash, prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) (event hash) ∂uniformRandomOracle ≤ ε (a + b) := by
  let Fails (c : (D × St) × QueryLog) (y : K.Kit × Bool) : Prop := bif y.2 then e' y.1 (cm' c.1 (K.leader y.1)).1 c.2 = none else e y.1 (cm c.1 0).1 c.2 = none
  let sent (c : (D × St) × QueryLog) (z : Answer) : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit) := let x := told z; let u := brought c.1 z
    if ∃ y, Fails c y then let y := Classical.epsilon (Fails c); ⟨y.1, .inl (u.2 y.1, y.2, bif y.2 then (cm' c.1 y.1).2 ++ x.2.1.2 y.1 else (cm c.1 y.1).2 ++ x.2.1.1 y.1)⟩ else let kit := (key x.1).1.1
      ⟨kit, .inr (askedOf ((((key x.1).1.2, u.1.1), (Y.outer kit).pack (key x.1).1.2 u.1.2 (u.2 kit)), (key x.1).2) (cm c.1 kit, x.2.1.1 kit) (cm' c.1 kit, x.2.1.2 kit) (x.2.2.1.getD ⟨[], [], none⟩) (Sound.given x.2.2.2))⟩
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
  have k := Proof.asked_bad (takes := takes) (e := e) (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) (log := c.2) (seals := (brought c.1 z).2 kit) (r := r) (π := proof) (scoreClass := (key name).2) (has kit) (model := (cm c.1 kit, π kit)) (safeguard := (cm' c.1 kit, π' kit)) packed ⟨(once kit).2, (once' kit).2⟩ taken (by have := lastStep_at (vk := (key name, (brought c.1 z).1)) last; exact this) fun ⟨w', a', s', b', x, y⟩ => by
    dsimp only at a' b'; rw [(once kit).1, all] at a'; rw [(once' kit).1] at b'; cases a'; cases b'.symm.trans (all' kit)
    exact wrong ⟨w, u, s, v, by rintro _ ⟨⟩; exact ⟨valid _ _ _ _ _ x, fun bits m => right _ _ _ _ _ _ _ (y bits m)⟩⟩
  dsimp only at k; rw [(once kit).1, (once' kit).1] at k; exact k
variable (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : Y.seals.Place → List ClientRequest → Prop}
  (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m.1.1⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m.1.1⟩ w s x y v)
include has valid right honest game
/-- **Soundness with links by kit, under the indexer's seals.** -/
theorem soundness (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ()) :
    Soundness (relation key Holds Tells Admits).withLinks (linked Y provider key index) (LinkingByKey.extractor _ _ ((Y.ahead provider key index).extractor (Y.seals.extractor _ key index model safeguards))) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_verify ..)) fun a b St committer prover few few' => ?_
  refine rarely_wrong (key := key) joins has game (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (fun c x => (((c.2.2.1.1 x.1).tag, (c.2.2.1.1 x.1).sealed), c.2.2.1.2)) id (Admits := Admits) valid right ?_
  rintro hash ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨m, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
  have ok kit : (Y.outer kit).Honest _ (Y.make.evaluate (endRule.on hash) kit) ∧ Check.at _ (takes kit (Y.make.evaluate (endRule.on hash) kit)) = some () := Proof.making_eq (Y := Y) _ kit ▸ honest _ kit
  exact ⟨⟨(ok · |>.2), taken _ name, (ok _).1.own (_, _) _ (taken _ name)⟩, yes, wrong⟩
omit joins honest game has valid right
variable (Y provider key index takes) in
/-- **Steps 5 and 7 under seals that the provider brings**: tag and seal of the batch's index, and those of all commit proofs. All are checked, and then stand in the keys. -/
def acceptsUnderSeals (model safeguard : K.Kit → Sealed) (x : ((Y.Tag × Bytes) × Y.Made) × Key × ((K.Kit → Bytes) × (K.Kit → Bytes)) × Option Request × (Link ⊕ (Option Link × Keyed.Proof))) : OracleAlgorithm 256 Bool :=
  (decides ((Y.outer (key x.2.1).1.1).inner.take ((key x.2.1).1.2, x.1.1.1) x.1.1.2 >>= fun _ => K.forAll fun kit => takes kit (x.1.2 kit))).bind fun taken =>
    ((linked Y provider key index).acceptsAll (allKeys Y provider key index (fun _ => ⟨x.1.1.1, x.1.1.2, default, [], default⟩, x.1.2)) model safeguard x.2).bind fun yes => .pure (taken && yes)
theorem run_underSeals (hash model safeguard x) : let h := endRule.on hash; let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (x.1.2 kit)).1, fun kit => ((Y.outer kit).keys (x.1.2 kit)).2)
    (acceptsUnderSeals Y provider key index takes model safeguard x).run hash = PMF.pure (decide ((Check.at h ((Y.outer (key x.2.1).1.1).inner.take ((key x.2.1).1.2, x.1.1.1) x.1.1.2) = some () ∧ ∀ kit, Check.at h (takes kit (x.1.2 kit)) = some ()) ∧
      (Check.at h (checkModel keys.1 model x.2.2.1.1) = some () ∧ Check.at h (checkSafeguards keys.2 safeguard x.2.2.1.2) = some ()) ∧ lastStep Y h keys (key x.2.1).1.1 (key x.2.1, x.1.1) model safeguard x.2.2.2.1 x.2.2.2.2 = true)) := by
  rw [acceptsUnderSeals, CommitAndProve.run_bind, run_decides, PMF.pure_bind, CommitAndProve.run_bind]
  erw [run_acceptsAll hash (run_decides ..) (run_decides ..) (run_verify ..), PMF.pure_bind]
  refine congrArg PMF.pure (Bool.eq_iff_iff.2 ?_)
  simp only [decide_eq_true_iff, Bool.and_eq_true, isSome_unit, Check.at_bind, Option.bind_eq_some_iff, forAll, at_forM, List.mem_finRange, forall_true_left]
  exact and_congr ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩ .rfl
include joins game has valid right
/-- **Soundness under any seals that pass.** The cheater sees the indexer's keys and names tags and seals last. -/
theorem soundUnderSeals (packs : ∀ h kit mode sealed made, let Z := Y.outer kit; Check.at h (Z.inner.take mode sealed) = some () → Check.at h (takes kit made) = some () →
      let all := Z.pack mode.1 sealed made; Z.own mode.1 all = sealed ∧ Z.once mode.1 all = Z.keys made ∧ Check.at h (Z.take mode.1 all) = some ()) :
    CheatsAtMost (linked Y provider key index) (LinkingByKey.extractor _ _ ((Y.ahead provider key index).extractor (Y.seals.extractor _ key index model safeguards))) (fun _ => acceptsUnderSeals Y provider key index takes)
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', (relation key Holds Tells Admits).withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_underSeals ..) fun a b St committer prover few few' => ?_
  refine rarely_wrong (key := key) joins has game (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (fun _ x => x.1) (·.2) (Admits := Admits) valid right ?_
  rintro hash ⟨c, x⟩ ⟨-, yes, wrong⟩
  obtain ⟨⟨a, b⟩, yes⟩ := of_decide_eq_true yes
  exact ⟨⟨b, a, packs _ _ (_, _) _ _ a (b _)⟩, yes, wrong⟩
end Kits.Outers.ByKit
namespace Beside
open KL.Final KL.Klv
variable {J : Final.Beside} {Key : Type} [Lifetime]
variable (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce J.sets) (key : Key → (outers J).seals.Place × ℕ) (provider : J.Made → (tagged J).Provider) (few : J.guards ≤ 16) (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets)
include rooms formed few one kept
/-- **Soundness with links by kit**, at the error of one kit. Reply and verdict are those of the key's room. -/
theorem onceSoundByKit : let Y := outers J; let I := index J fun name => ⟨(key name).1.1, (key name).1.2.1⟩; let O := Y.ahead provider key I
    Soundness (relation J key).withLinks (Kits.Outers.ByKit.linked Y provider key I) (LinkingByKey.extractor _ _ (O.extractor (Y.seals.extractor _ key I (Sets.extractor J.sets) (safeguardsExtractor J)))) fun a b => indexedError (a + b) :=
  let room name : Σ kit, (J.sets kit).Room := ⟨(key name).1.1, (key name).1.2.1⟩
  Kits.Outers.ByKit.soundness (Y := outers J) (taggedJoins one) (onceHonest formed.2.1) (sealedGameOnce rooms formed room few kept) (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id)
    fun h name => (index_honest (formedOnce formed).2 room h name (key name).1.2.2).taken
/-- **The same under any seals that pass.** -/
theorem onceSoundByKit_underSeals : let Y := outers J; let I := index J fun name => ⟨(key name).1.1, (key name).1.2.1⟩; let O := Y.ahead provider key I
    CheatsAtMost (Kits.Outers.ByKit.linked Y provider key I) (LinkingByKey.extractor _ _ (O.extractor (Y.seals.extractor _ key I (Sets.extractor J.sets) (safeguardsExtractor J))))
      (fun _ => Kits.Outers.ByKit.acceptsUnderSeals Y provider key I (onceTakes J)) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', (relation J key).withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) :=
  Kits.Outers.ByKit.soundUnderSeals (Y := outers J) (taggedJoins one) (sealedGameOnce rooms formed (fun name => ⟨(key name).1.1, (key name).1.2.1⟩) few kept) (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J)
    (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) oncePacks
end Beside
end KL.Keyed
