-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnSound.lean: binding and soundness of the steps of KL/KeyedGOwnSteps, from the game on digests; and all four properties. -/
import KL.KeyedGOwnServes
import KL.OnceSchemeAny
noncomputable section
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
local notation "Det" => DeterministicOracleAlgorithm
/-- What one kit extracts is its reading of what the argument extracts. -/
structure JoinsAlone (K : Kits) (e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)) (e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit))
    (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) : Prop where
  weights : ∀ kit c log, ∀ w ∈ e kit c log, ∃ m ∈ model c log, K.weights m kit = w
  safeguard : ∀ kit d log, ∀ g ∈ e' kit (d (K.guardOf kit)) log, ∃ s ∈ safeguards d log, K.safeguard s kit = g
namespace Outers.Own
variable {K : Kits} {Y : K.Outers} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {h : Hash}
namespace Proof
/-- The link of one kit. -/
def linkAt (kit : K.Kit) (link : Option (Links K)) : Option ((Bytes × Bytes) × Bytes × Bytes) := link.bind fun l => (l.1 kit).map (·, l.2 kit)
theorem lone {kit : K.Kit} {key c file} : (Check.at h (checkModelAt kit key c file) = some () → Check.at h (Paths.Once.perhaps key (K.modes kit).model (K.modes kit).randomString (modelDigest c) (some file)) = some ()) ∧
    (Check.at h (checkSafeguardAt kit key c file) = some () → Check.at h (Paths.Once.perhaps key (K.part kit) (K.modes kit).randomString (masterDigest c (K.guardOf kit)) (some file)) = some ()) := by
  constructor <;> intro yes <;> have := Once.Proof.loneFile yes <;> simp only [modelOf, safeguardOf, cut, List.take_append_drop] at this <;> exact this
/-- After a yes of step 7 the key's kit takes the joined files, under bytes that pack these seals. -/
theorem joined_of (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {keys : Held K × Held K} {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {c c' request link proof packed} : let kit := vk.1.1.1; let Z := Y.outer kit
    Check.at h (Z.inner.take (vk.1.1.2, vk.2.1) vk.2.2) = some () → Z.own vk.1.1.2 packed = vk.2.2 ∧ Z.once vk.1.1.2 packed = (keys.1 kit, keys.2 kit) ∧ Check.at h (Z.take vk.1.1.2 packed) = some () →
    lastStep h keys ⟨vk, keys.1 kit, keys.2 kit⟩ c c' (some request) (.inr (link, proof)) = true →
      Once.Joined Z (K.part kit) (K.Fits kit) h (vk.1.1.2, vk.2.1) packed vk.1.2 (modelOf kit c proof.1.1) (safeguardOf kit c' proof.1.2) (linkAt kit link) request proof.2 := by
  intro kit Z taken ⟨a, b, d⟩ yes
  obtain ⟨linked, last⟩ := lastStep_iff.1 yes; obtain ⟨once, last⟩ := checkAt_iff.1 last
  rw [Once.Proof.joined_iff (has kit)]; dsimp only; rw [a, b]
  refine ⟨⟨taken, d⟩, once, fun l m => ?_, ?_⟩
  · obtain ⟨x, u, v⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨y, w, rfl⟩ := Option.map_eq_some_iff.1 v
    exact (eachGiven_iff.1 (linked x u).1).2 kit y w
  obtain _ | l := link; · exact last
  obtain ⟨y, w⟩ := Option.isSome_iff_exists.1 (linked l rfl).2
  simp only [linkAt, Option.bind_some] at last ⊢; erw [w] at last ⊢; exact last
/-- Given one kit's files alone, steps 5 and 7 say just that. -/
theorem steps_iff (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {keys : Held K × Held K} {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {c c' request} {link : Option ((Bytes × Bytes) × Bytes × Bytes)} {files proof packed} :
    let kit := vk.1.1.1; let Z := Y.outer kit
    Check.at h (Z.inner.take (vk.1.1.2, vk.2.1) vk.2.2) = some () → Z.own vk.1.1.2 packed = vk.2.2 ∧ Z.once vk.1.1.2 packed = (keys.1 kit, keys.2 kit) ∧ Check.at h (Z.take vk.1.1.2 packed) = some () →
    (((Check.at h (eachGiven (only kit files.1) fun kit => checkModelAt kit (keys.1 kit) c) = some () ∧ Check.at h (eachGiven (only kit files.2) fun kit => checkSafeguardAt kit (keys.2 kit) c') = some ()) ∧
      lastStep h keys ⟨vk, keys.1 kit, keys.2 kit⟩ c c' (some request) (.inr (link.map fun l => (only kit l.1, fun _ => l.2), files, proof)) = true) ↔
      Once.Joined Z (K.part kit) (K.Fits kit) h (vk.1.1.2, vk.2.1) packed vk.1.2 (modelOf kit c files.1) (safeguardOf kit c' files.2) link request proof) := by
  intro kit Z taken packs
  have own {α} (x : α) : only kit x kit = some x := if_pos rfl
  have e : linkAt kit (link.map fun l => (only kit l.1, fun _ => l.2)) = link := by cases link; exacts [rfl, congrArg (Option.map _) (own _)]
  refine ⟨fun yes => e ▸ joined_of has taken packs yes.2, fun yes => ?_⟩
  rw [Once.Proof.joined_iff (has kit)] at yes; dsimp only at yes; rw [packs.1, packs.2.1] at yes
  obtain ⟨-, once, linked, last⟩ := yes
  refine ⟨⟨only_iff.2 once.1, only_iff.2 once.2⟩, lastStep_iff.2 ⟨fun _ m => ?_, checkAt_iff.2 ⟨once, ?_⟩⟩⟩
  · obtain ⟨l, z, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨only_iff.2 (linked l z), Option.isSome_of_eq_some (own _)⟩
  cases link; · exact last
  simp only [Option.map_some, Option.bind_some]; erw [own]; exact last
theorem run_only (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (f) (own : Key → Paths.Indexed Y.Tag) (made : Y.Made) (name c c' request) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) (files : Bytes × Bytes) (proof packed) {yes : Prop} {_ : Decidable yes} :
    let h := endRule.on f; let kit := (key name).1.1; let Z := Y.outer kit; let mode := ((key name).1.2, (own name).tag)
    Check.at h (Z.inner.take mode (own name).sealed) = some () → Z.own mode.1 packed = (own name).sealed ∧ Z.once mode.1 packed = Z.keys (made kit) ∧ Check.at h (Z.take mode.1 packed) = some () →
    (Once.Joined Z (K.part kit) (K.Fits kit) h mode packed (key name).2 (modelOf kit c files.1) (safeguardOf kit c' files.2) link request proof ↔ yes) →
    ((linking Y provider key index).argument.acceptsAll (allKeys Y provider key index (own, made)) c c' (name, (only kit files.1, only kit files.2), some request, .inr (link.map fun l => (only kit l.1, fun _ => l.2), files, proof))).run f = PMF.pure (decide yes) := by
  intro h kit Z mode taken packs k
  refine (run_acceptsAll (A := (linking Y provider key index).argument) f (run_decides ..) (run_decides ..) (run_verify ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 ?_))
  simp only [decide_eq_true_iff, Bool.and_eq_true, isSome_unit]
  exact (steps_iff (keys := (fun j => ((Y.outer j).keys (made j)).1, fun j => ((Y.outer j).keys (made j)).2)) (vk := (key name, (own name).tag, (own name).sealed)) has taken packs).trans k
end Proof
open KL.Keyed.Kits.Outers.Own.Proof hiding lastStep Links
variable {takes e e' Valid IsVerdict model safeguards} {ε : ℕ → ℝ≥0∞} (joins : K.JoinsAlone e e' model safeguards) (honest : Y.Honest takes)
  (game : OnDigests ((Once.both index Y.make).underRule endRule) (fun h (c : K.Told) log (x : Σ kit, Y.Brought kit) => Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under c x.1) log x.2) ε)
namespace Proof
/-- A given file of the model, or of a safeguard. -/
def someFile (made : Y.Made) (guard : Bool) (files : K.Kit → Option Bytes) : Σ kit, Y.Brought kit := let kit : K.Kit := Classical.epsilon fun kit => (files kit).isSome
  ⟨kit, .inl (made kit, guard, (files kit).getD [])⟩
include joins honest
theorem noModel {c c' files log} : let made := Y.make.evaluate h; let x := someFile made false files
    Check.at h (eachGiven files fun kit => checkModelAt kit ((Y.outer kit).keys (made kit)).1 c) = some () → model (modelDigest c) log = none →
      Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under (modelDigest c, masterDigest c') x.1) log x.2 := by
  intro made x yes no
  obtain ⟨a, b⟩ := eachGiven_iff.1 yes
  obtain ⟨file, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
  refine ⟨⟨by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).2, by rw [m]; exact lone.1 (b _ _ m)⟩, Option.eq_none_iff_forall_ne_some.2 fun w u => ?_⟩
  obtain ⟨_, v, -⟩ := joins.weights _ _ _ w u; cases no.symm.trans v
theorem noSafeguards {c c' files log} : let made := Y.make.evaluate h; let x := someFile made true files
    Check.at h (eachGiven files fun kit => checkSafeguardAt kit ((Y.outer kit).keys (made kit)).2 c') = some () → safeguards (masterDigest c') log = none →
      Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under (modelDigest c, masterDigest c') x.1) log x.2 := by
  intro made x yes no
  obtain ⟨a, b⟩ := eachGiven_iff.1 yes
  obtain ⟨file, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
  refine ⟨⟨by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).2, by rw [m]; exact lone.2 (b _ _ m)⟩, Option.eq_none_iff_forall_ne_some.2 fun w u => ?_⟩
  obtain ⟨_, v, -⟩ := joins.safeguard _ (masterDigest c') _ w u; cases no.symm.trans v
end Proof
include joins honest game
theorem members : let A := (linking Y provider key index).argument; let E := (linking Y provider key index).extractor (extractor Y provider key index model safeguards)
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1))
      fun c x => someFile c.1.2.2.1.2 false x).2
    rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, x⟩ ⟨m, yes, no⟩
    obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
    exact Proof.noModel (Valid := Valid) (IsVerdict := IsVerdict) joins honest (isSome_unit.1 yes) no
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1))
      fun c x => someFile c.1.2.2.1.2 true x).2
    rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, x⟩ ⟨m, yes, no⟩
    obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
    exact Proof.noSafeguards (Valid := Valid) (IsVerdict := IsVerdict) joins honest (isSome_unit.1 yes) no
variable (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : Y.seals.Place → List ClientRequest → Prop}
  (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m⟩ w s x y v)
  (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ())
include has valid right taken
attribute [local irreducible] Proof.lastStep in
theorem soundness : Soundness (relation key Holds Tells Admits).withLinks (linking Y provider key index).argument ((linking Y provider key index).extractor (extractor Y provider key index model safeguards)) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_verify ..)) fun a b St committer prover few few' => ?_
  let sent (c : (Digests × Digests × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog)
      (x : Key × ((K.Kit → Option Bytes) × (K.Kit → Option Bytes)) × Option Request × (Proof.Links K ⊕ (Option (Proof.Links K) × (Bytes × Bytes) × Keyed.Proof))) : Σ kit, Y.Brought kit :=
    let made := c.1.2.2.1; let kit := (key x.1).1.1; let own := made.1 x.1
    let lone := if model (modelDigest c.1.1) c.2 = none then someFile made.2 false x.2.1.1 else someFile made.2 true x.2.1.2
    x.2.2.1.elim lone fun r => x.2.2.2.elim (fun _ => lone) fun y => ⟨kit, .inr ((key x.1).2 :: r.words, r.reply, (((key x.1).1.2, own.tag), (Y.outer kit).pack (key x.1).1.2 own.sealed (made.2 kit),
      whole (modelOf kit c.1.1 y.2.1.1) (safeguardOf kit c.1.2.1 y.2.1.2) y.2.2, linkFiles (linkAt kit y.1)), y.2.2.evidence)⟩
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1)) sent).2
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨m, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
  change ¬∃ w ∈ model (modelDigest cm) log, ∃ s ∈ safeguards (masterDigest cm') log, ∀ r ∈ request, (relation key Holds Tells Admits).holds name w s r at wrong
  generalize HashRule.on endRule hash = h at yes ⊢
  let Lost (x : Σ kit, Y.Brought kit) := Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under (modelDigest cm, masterDigest cm') x.1) log x.2
  obtain _ | r := request
  · change Lost (ite ..)
    split; · exact Proof.noModel (Valid := Valid) (IsVerdict := IsVerdict) joins honest yes.1.1 ‹_›
    obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 ‹_›
    exact Proof.noSafeguards (Valid := Valid) (IsVerdict := IsVerdict) joins honest yes.1.2 (Option.eq_none_iff_forall_ne_some.2 fun s v => wrong ⟨w, u, s, v, nofun⟩)
  obtain _ | ⟨link, files, proof⟩ := proof; · unfold Proof.lastStep at yes; cases yes.2
  let kit := (key name).1.1; let made := Y.make.evaluate h
  have ok : (Y.outer kit).Honest h (made kit) := by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).1
  obtain ⟨-, -, client, bits⟩ := joined_of (keys := (fun j => ((Y.outer j).keys (made j)).1, fun j => ((Y.outer j).keys (made j)).2)) (vk := (key name, (index.evaluate h name).tag, (index.evaluate h name).sealed)) has (taken h name)
    (ok.own (_, _) _ (taken h name)) yes.2
  refine ⟨⟨rfl, isSome_unit.1 client⟩, fun ⟨w, u, g, v, x, y⟩ => ?_⟩
  obtain ⟨w, u', rfl⟩ := joins.weights _ _ _ w u; obtain ⟨s, v', rfl⟩ := joins.safeguard _ (masterDigest cm') _ g v
  exact wrong ⟨w, u', s, v', by rintro _ ⟨⟩; exact ⟨valid _ _ _ _ _ x, fun b m => right _ _ _ _ _ _ _ (y b (bits b m))⟩⟩
/-- **All four**, from the argument below and the game on digests. -/
theorem secure (keeps : ∀ master, K.guardOf (K.keeper master) = master) {strict} (more : ∀ d log s, strict d log = some s → safeguards d log = some s) {inner count N links turns α ζ} (few : N ≤ turns) :
    let below := Y.named provider key index model strict inner count; let R := relation key Holds Tells Admits
    below.Secure R N links turns α (fun a b => ε (a + b)) (fun a b => ε (a + b)) ζ → (named Y provider key index model safeguards below.simulator).Secure R N links turns α (fun a b => ε (a + b)) (fun a b => ε (a + b)) ζ := by
  intro below R ⟨_, complete, ⟨_, _, one, one'⟩, _, hidden⟩
  have index : (linking Y provider key index).argument.index = (Y.ahead provider key index).linking.argument.index.bind fun o => .pure (o.map (relays Y provider key index).keys) := by
    rw [index_eq, Outers.Proof.index_eq]; exact .symm (.trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..) rfl)
  have m := members (provider := provider) (key := key) joins honest game
  refine .of_linked few ⟨Proof.completeness keeps complete, ⟨m.1, m.2, ?_, ?_⟩, soundness joins honest game has valid right taken, Proof.zeroKnowledge hidden⟩
  · exact Relays.cheats index (fun c _ => (modelDigest c, [])) (fun c kit => (masterDigest c (K.guardOf kit), [])) one (fun _ _ _ _ => rfl) fun _ _ _ _ _ => id
  · refine Relays.cheats index (fun c _ => (modelDigest c, [])) (fun c kit => (masterDigest c (K.guardOf kit), [])) one' (fun _ _ _ _ => rfl) fun _ _ c tr _ => mt fun u => more _ _ _ ?_
    exact (congrArg (strict · tr) (funext fun j => congrArg (masterDigest c) (keeps j).symm)).trans u
end Outers.Own
end KL.Keyed.Kits
