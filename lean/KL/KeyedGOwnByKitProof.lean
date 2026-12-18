-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnByKitProof.lean: all four properties of KL/KeyedGOwnByKit, from those below and the game on digests, and the verifier at a key. After KL/KeyedGOwnServes and KL/KeyedGOwnSound. -/
import KL.KeyedGOwnByKit
import KL.KeyedGOwnSecure
import KL.KeyedGKitsSecure
noncomputable section
namespace KL.Keyed.Kits.Outers.Own.ByKit
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
open KL.Keyed.Kits.Outers.Own.Proof (checkAt_iff eachGiven_iff only_iff master_ofFn cut_joined someFile)
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
abbrev linked := (byKit Y provider key index).argument fun name => (key name).1.1
def allKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (linked Y provider key index).Keys :=
  Argument.Keys.withGroups (A := argument Y provider key index) (fun name => (key name).1.1) (keys Y provider key index ((Y.ahead provider key index).keys (Seals.Proof.keys Y.seals _ key index endRule made.1) (Y.keysOf made.2)))
def relays : Relays (Outers.ByKit.linked Y provider key index) (linked Y provider key index) where
  keys below := Argument.Keys.withGroups (A := argument Y provider key index) (fun name => (key name).1.1) (keys Y provider key index (CommitAndProve.Preprocessing.Proof.ByKey.downKeys _ _ below))
  published p := (([(p.1.1 0).1], (some <| joined p.1.1 p.1.2 ·)), .ofFn fun master => (p.2.1 (K.keeper master)).1, (some <| joined p.2.1 p.2.2 ·))
  proof p name := Sum.map id (Prod.map id ((joined p.1.1 p.1.2 (key name).1.1, joined p.2.1 p.2.2 (key name).1.1), ·))
  state p s := (s.1, (joined p.1.1 p.1.2, joined p.2.1 p.2.2), s.2)
variable {Y provider key index} {h : Hash}
def checkLink (keys : Held K × Held K) (kit : K.Kit) (c c' : Digests) (link : Link) : Check Unit := Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (modelDigest c, []) (masterDigest c' (K.guardOf kit), []) link.1 link.2
/-- What step 7 with links says. -/
def lastStep (h : Hash) (keys : Held K × Held K) (kit : K.Kit) (vk : VerifierKey Y) (c c' : Digests) : Option Request → Link ⊕ (Option Link × (Bytes × Bytes) × Keyed.Proof) → Bool
  | none, .inl link => (Check.at h (checkLink keys kit c c' link)).isSome
  | some request, .inr (none, proof) => (Check.at h (checkAt vk c c' none request proof)).isSome
  | some request, .inr (some link, proof) => (Check.at h (checkLink keys kit c c' link)).isSome && (Check.at h (checkAt vk c c' (some link.1) request proof)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (keys kit vk c c') : ∀ request proof, ((linked Y provider key index).verify ((keys, kit), vk) c c' request proof).run hash =
    PMF.pure (lastStep (endRule.on hash) (fun kit => (keys.1.2 kit).1, fun kit => (keys.2.2 kit).1) kit vk c c' request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
theorem lastStep_iff {keys kit} {vk : VerifierKey Y} {c c' request link proof} : lastStep h keys kit vk c c' (some request) (.inr (link, proof)) = true ↔
    (∀ l ∈ link, Check.at h (checkLink keys kit c c' l) = some ()) ∧ Check.at h (checkAt vk c c' (link.map (·.1)) request proof) = some () := by
  cases link
  · exact isSome_unit.trans ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [lastStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
theorem index_eq : (linked Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key index made)) := by
  simp only [LinkingByKey.argument, argument, CommitKeys.argument, Seals.argumentBy, ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem index_run (f) : (linked Y provider key index).index.run f = .pure (some (allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
theorem below_run (f) : (Outers.ByKit.linked Y provider key index).index.run f = .pure (some (Outers.ByKit.allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [Outers.ByKit.index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
theorem runs (f) : (relays Y provider key index).Runs f (Outers.ByKit.allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f))) := by
  refine ⟨below_run f, index_run f, fun model guard => ?_, fun p s name request => ?_⟩
  · simp only [Argument.commits, LinkingByKey.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request <;> simp only [LinkingByKey.argument, byKit, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> rfl
def simulates (S : (linksBelow Y provider key index).Simulator Unit) : (relays Y provider key index).Simulates (S.linked _) ((simulatorByKit Y provider key index S).linked _) where
  state p s := (s.1, (joined p.1.1 p.1.2, joined p.2.1 p.2.2), s.2)
  start := by
    simp only [LinkingByKey.Simulator.linked, simulatorByKit, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [LinkingByKey.Simulator.linked, simulatorByKit, PMF.map_comp]; rfl
  prove _ _ x shown := by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, simulatorByKit, PMF.map_comp] <;> rfl
section
variable {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {budget}
theorem completeness (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness R (Outers.ByKit.linked Y provider key index) budget α) : Completeness R (linked Y provider key index) budget α := by
  refine Relays.completeness below fun f => ⟨_, runs f, fun model guard => ?_, fun p => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, master_ofFn]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun x => congrArg (PMF.bind · _) ?_)))
    simp only [CommitKeys.argument, Seals.argumentBy, Kits.argument, keeps]
  intro q keys a b
  replace a := Outers.Proof.model_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit q.1.1 (joined p.1.1 p.1.2 kit) = (p.1.1 kit, p.1.2 kit) := cut_joined (a kit).1 (Once.Proof.under_iff.1 (a kit).2).1.2
  have d kit : masterDigest q.2.1 (K.guardOf kit) = (p.2.1 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit q.2.1 (joined p.2.1 p.2.2 kit) = (p.2.1 kit, p.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit : Check.at (endRule.on f) (checkModelAt kit (keys.1.1.2 kit).1 q.1.1 (joined p.1.1 p.1.2 kit)) = some () := by rw [checkModelAt, e]; exact (a kit).2
  have v kit : Check.at (endRule.on f) (checkSafeguardAt kit (keys.1.2.2 kit).1 q.2.1 (joined p.2.1 p.2.2 kit)) = some () := by rw [checkSafeguardAt, e']; exact (b kit).2
  refine ⟨⟨CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact u kit⟩), CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit⟩)⟩, fun name request π yes => ?_⟩
  replace yes := (Indexed.Proof.passes_iff (Outers.ByKit.run_verify ..)).1 yes
  refine (Indexed.Proof.passes_iff (run_verify ..)).2 ?_
  have links {held : Held K × Held K} {kit l} (k : Check.at (endRule.on f) (Once.checkLinks (K.part kit) (held.1 kit, held.2 kit) (p.1.1 kit) (p.2.1 kit) (Prod.fst l) l.2) = some ()) : Check.at (endRule.on f) (checkLink held kit q.1.1 q.2.1 l) = some () := by
    rw [checkLink, d, show modelDigest q.1.1 = (p.1.1 kit).1 from (a kit).1.symm]; exact k
  match request, π, yes with
  | none, .inl _, yes => exact isSome_unit.2 (links (isSome_unit.1 yes))
  | some _, .inr (link, _), yes =>
    let made := ((Once.both index Y.make).evaluate (endRule.on f)).1 name
    have yes := Outers.ByKit.lastStep_at (vk := (key name, made.tag, made.sealed)) yes
    obtain ⟨x, y⟩ := Once.Proof.lastStep_iff.1 yes
    refine lastStep_iff.2 ⟨fun l m => links (x l m), checkAt_iff.2 ⟨⟨u _, v _⟩, ?_⟩⟩
    erw [e, e']; cases link <;> exact y
end
/-- Step 7 says yes just if the key's kit takes the joined files, under bytes that pack these seals. -/
theorem joined_iff (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {keys : Held K × Held K} {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {c c' request link proof packed} : let kit := vk.1.1.1; let Z := Y.outer kit
    Check.at h (Z.inner.take (vk.1.1.2, vk.2.1) vk.2.2) = some () → Z.own vk.1.1.2 packed = vk.2.2 ∧ Z.once vk.1.1.2 packed = (keys.1 kit, keys.2 kit) ∧ Check.at h (Z.take vk.1.1.2 packed) = some () →
    (lastStep h keys kit ⟨vk, keys.1 kit, keys.2 kit⟩ c c' (some request) (.inr (link, proof)) = true ↔
      Once.Joined Z (K.part kit) (K.Fits kit) h (vk.1.1.2, vk.2.1) packed vk.1.2 (modelOf kit c proof.1.1) (safeguardOf kit c' proof.1.2) link request proof.2) := by
  intro kit Z taken ⟨a, b, d⟩
  rw [lastStep_iff, checkAt_iff, Once.Proof.joined_iff (has kit)]; dsimp only; rw [a, b]
  exact ⟨fun ⟨linked, once, last⟩ => ⟨⟨taken, d⟩, once, linked, by cases link <;> exact last⟩, fun ⟨_, once, linked, last⟩ => ⟨linked, once, by cases link <;> exact last⟩⟩
theorem run_only (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (f) (own : Key → Paths.Indexed Y.Tag) (made : Y.Made) (name c c' request) (link : Option Link) (files : Bytes × Bytes) (proof packed) {yes : Prop} {_ : Decidable yes} :
    let h := endRule.on f; let kit := (key name).1.1; let Z := Y.outer kit; let mode := ((key name).1.2, (own name).tag)
    Check.at h (Z.inner.take mode (own name).sealed) = some () → Z.own mode.1 packed = (own name).sealed ∧ Z.once mode.1 packed = Z.keys (made kit) ∧ Check.at h (Z.take mode.1 packed) = some () →
    (Once.Joined Z (K.part kit) (K.Fits kit) h mode packed (key name).2 (modelOf kit c files.1) (safeguardOf kit c' files.2) link request proof ↔ yes) →
    ((linked Y provider key index).acceptsAll (allKeys Y provider key index (own, made)) c c' (name, (only kit files.1, only kit files.2), some request, .inr (link, files, proof))).run f = PMF.pure (decide yes) := by
  intro h kit Z mode taken packs k
  refine (run_acceptsAll (A := linked Y provider key index) f (run_decides ..) (run_decides ..) (run_verify ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 ?_))
  simp only [decide_eq_true_iff, Bool.and_eq_true, isSome_unit]
  have j := joined_iff (keys := (fun j => ((Y.outer j).keys (made j)).1, fun j => ((Y.outer j).keys (made j)).2)) (vk := (key name, (own name).tag, (own name).sealed)) (c := c) (c' := c') (request := request) (link := link) (proof := (files, proof)) has taken packs
  refine (and_iff_right_of_imp fun y => ?_).trans (j.trans k)
  have once := (checkAt_iff.1 (lastStep_iff.1 y).2).1
  exact ⟨only_iff.2 once.1, only_iff.2 once.2⟩
variable {takes e e' Valid IsVerdict model safeguards} {ε : ℕ → ℝ≥0∞} (joins : K.JoinsAlone e e' model safeguards) (honest : Y.Honest takes)
  (game : OnDigests ((Once.both index Y.make).underRule endRule) (fun h (c : K.Told) log (x : Σ kit, Y.Brought kit) => Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under c x.1) log x.2) ε)
  (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : Y.seals.Place → List ClientRequest → Prop}
  (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m⟩ w s x y v)
  (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ())
include joins honest game has valid right taken
attribute [local irreducible] lastStep in
theorem soundness : Soundness (relation key Holds Tells Admits).withLinks (linked Y provider key index) ((byKit Y provider key index).extractor _ (extractor Y provider key index model safeguards)) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_verify ..)) fun a b St committer prover few few' => ?_
  let sent (c : (Digests × Digests × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog)
      (x : Key × ((K.Kit → Option Bytes) × (K.Kit → Option Bytes)) × Option Request × (Link ⊕ (Option Link × (Bytes × Bytes) × Keyed.Proof))) : Σ kit, Y.Brought kit :=
    let made := c.1.2.2.1; let kit := (key x.1).1.1; let own := made.1 x.1
    let lone := if model (modelDigest c.1.1) c.2 = none then someFile made.2 false x.2.1.1 else someFile made.2 true x.2.1.2
    x.2.2.1.elim lone fun r => x.2.2.2.elim (fun _ => lone) fun y => ⟨kit, .inr ((key x.1).2 :: r.words, r.reply, (((key x.1).1.2, own.tag), (Y.outer kit).pack (key x.1).1.2 own.sealed (made.2 kit),
      whole (modelOf kit c.1.1 y.2.1.1) (safeguardOf kit c.1.2.1 y.2.1.2) y.2.2, linkFiles y.1), y.2.2.evidence)⟩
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
  obtain _ | ⟨link, files, proof⟩ := proof; · unfold lastStep at yes; cases yes.2
  let kit := (key name).1.1; let made := Y.make.evaluate h
  have ok : (Y.outer kit).Honest h (made kit) := by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).1
  obtain ⟨-, -, client, bits⟩ := (joined_iff (keys := (fun j => ((Y.outer j).keys (made j)).1, fun j => ((Y.outer j).keys (made j)).2)) (vk := (key name, (index.evaluate h name).tag, (index.evaluate h name).sealed)) has (taken h name)
    (ok.own (_, _) _ (taken h name))).1 yes.2
  refine ⟨⟨rfl, isSome_unit.1 client⟩, fun ⟨w, u, g, v, x, y⟩ => ?_⟩
  obtain ⟨w, u', rfl⟩ := joins.weights _ _ _ w u; obtain ⟨s, v', rfl⟩ := joins.safeguard _ (masterDigest cm') _ g v
  exact wrong ⟨w, u', s, v', by rintro _ ⟨⟩; exact ⟨valid _ _ _ _ _ x, fun b m => right _ _ _ _ _ _ _ (y b (bits b m))⟩⟩
/-- **All four**, from the argument below and the game on digests. -/
theorem secure (keeps : ∀ master, K.guardOf (K.keeper master) = master) {strict} (more : ∀ d log s, strict d log = some s → safeguards d log = some s) {inner count N links turns α ζ} :
    let below := Y.namedByKit provider key index model strict inner count; let R := relation key Holds Tells Admits; let group name := (key name).1.1
    below.Secure R group N links turns α (fun a b => ε (a + b)) (fun a b => ε (a + b)) ζ →
      (namedByKit Y provider key index model safeguards below.simulator).Secure R group N links turns α (fun a b => ε (a + b)) (fun a b => ε (a + b)) ζ := by
  intro below R group ⟨_, complete, ⟨_, _, one, one'⟩, _, hidden⟩
  have index : (linked Y provider key index).index = (Outers.ByKit.linked Y provider key index).index.bind fun o => .pure (o.map (relays Y provider key index).keys) := by
    rw [index_eq, Outers.ByKit.index_eq]; exact .symm (.trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..) rfl)
  have m := members (provider := provider) (key := key) joins honest game
  refine .of_linked ⟨completeness keeps complete, ⟨(CommitAndProve.Preprocessing.Proof.ByKey.cheats_iff ..).2 (CommitAndProve.Preprocessing.Proof.cheats_of_linked _ m.1 :),
    (CommitAndProve.Preprocessing.Proof.ByKey.cheats_iff ..).2 (CommitAndProve.Preprocessing.Proof.cheats_of_linked _ m.2 :), ?_, ?_⟩, soundness joins honest game has valid right taken, Relays.zeroKnowledge (fun f => ⟨_, runs f⟩) (simulates _) hidden⟩
  · exact Relays.cheats index (fun c _ => (modelDigest c, [])) (fun c kit => (masterDigest c (K.guardOf kit), [])) one (fun _ _ _ _ => rfl) fun _ _ _ _ _ => id
  · refine Relays.cheats index (fun c _ => (modelDigest c, [])) (fun c kit => (masterDigest c (K.guardOf kit), [])) one' (fun _ _ _ _ => rfl) fun _ _ c tr _ => mt fun u => more _ _ _ ?_
    exact (congrArg (strict · tr) (funext fun j => congrArg (masterDigest c) (keeps j).symm)).trans u
end KL.Keyed.Kits.Outers.Own.ByKit
