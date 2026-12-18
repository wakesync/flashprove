-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsTie.lean: steps 5 and 7 with links by kit against the Lean verifier under all keys, and the checkers' yeses for kits with their own counts. After KL/KeyedOnceKitsTie, KL/KeyedOnceTopKits and KL/KeyedKits. -/
import KL.KeyedGKits
import KL.KeyedGKitsSound
import KL.KeyedOnceTopKits
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Top (atKit CutAtHeads cutAtHeads proofOfFiles)
open Quick.Run (L)
open Keyed.Proof.Sound
open scoped ENNReal Classical
namespace Kits.Outers.ByKit
variable {K : Kits} (Y : K.Outers) (h : Hash) (made : Y.Made) (model safeguard : (K.Kit → Sealed) × (K.Kit → Bytes))
/-- A kit's one-time files, and this link, pass under the keys of these indexes. -/
def Alone (kit : K.Kit) (link : Option Link) : Prop := let M := K.modes kit; let keys := (Y.outer kit).keys (made kit)
  (Check.at h (Once.checkUnder M.model M.randomString keys.1 (model.1 kit) (model.2 kit)) = some () ∧ Check.at h (Once.checkUnder (K.part kit) M.randomString keys.2 (safeguard.1 kit) (safeguard.2 kit)) = some ()) ∧
  ∀ l ∈ link, Check.at h (Once.checkLinks (K.part kit) keys (model.1 kit) (safeguard.1 kit) l.1 l.2) = some ()
variable {Y h made model safeguard} {link : Option Link}
theorem lastStep_iff {keys} {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {model safeguard : K.Kit → Sealed} {request proof} : lastStep Y h keys vk.1.1.1 vk model safeguard (some request) (.inr (link, proof)) = true ↔ let kit := vk.1.1.1
    (∀ l ∈ link, Check.at h (Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (model kit) (safeguard kit) l.1 l.2) = some ()) ∧ Check.at h (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 vk.1.2
      ((model kit).1, link.elim (model kit).2 (·.1.1)) ((safeguard kit).1, link.elim (safeguard kit).2 (·.1.2)) request proof) = some () := by
  cases link
  · exact isSome_unit.trans ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [lastStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.elim_some]; rfl
/-- All kits' one-time files pass alone, and the key's kit takes the joined files under bytes that pack these seals. -/
theorem steps_iff (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {request proof packed} : let kit := vk.1.1.1; let Z := Y.outer kit
    let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    Check.at h (Z.inner.take (vk.1.1.2, vk.2.1) vk.2.2) = some () → Z.own vk.1.1.2 packed = vk.2.2 ∧ Z.once vk.1.1.2 packed = Z.keys (made kit) ∧ Check.at h (Z.take vk.1.1.2 packed) = some () →
    (((Check.at h (checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧ lastStep Y h keys kit vk model.1 safeguard.1 (some request) (.inr (link, proof)) = true) ↔
      (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (K.leader other)).1) ∧ Alone Y h made model safeguard other (if other = kit then link else none)) ∧
      Once.Joined Z (K.part kit) (K.Fits kit) h (vk.1.1.2, vk.2.1) packed vk.1.2 (atKit kit model) (atKit kit safeguard) link request proof) := by
  intro kit Z keys taken ⟨a, b, c⟩
  rw [Once.Proof.joined_iff (has kit), Proof.model_iff, Proof.safeguards_iff, lastStep_iff]; dsimp only; rw [a, b]
  refine ⟨fun ⟨⟨m, g⟩, linked, last⟩ => ⟨fun j => ⟨⟨(m j).1, (g j).1⟩, ⟨(m j).2, (g j).2⟩, ?_⟩, ⟨taken, c⟩, ⟨(m kit).2, (g kit).2⟩, linked, last⟩,
    fun ⟨all, _, _, linked, last⟩ => ⟨⟨fun j => ⟨(all j).1.1, (all j).2.1.1⟩, fun j => ⟨(all j).1.2, (all j).2.1.2⟩⟩, linked, last⟩⟩
  split; · subst j; exact linked
  exact nofun
theorem allKeys_run {provider Key} {key : Key → Y.seals.Place × ℕ} {index} (f) : (linked Y provider key index).index.run f =
    .pure (some (allKeys Y provider key index (index.evaluate (endRule.on f), fun kit => (Y.outer kit).make.evaluate (endRule.on f)))) := by
  rw [index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind, Once.Proof.both_eq, Proof.make_eq]; rfl
/-- Steps 5 and 7 under the keys of any indexes. -/
theorem run_all {provider Key} {key : Key → Y.seals.Place × ℕ} {index} (f) (own : Key → Paths.Indexed Y.Tag) (name request proof) {yes : Prop} {_ : Decidable yes} : let h := endRule.on f
    let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    (((Check.at h (checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧
      lastStep Y h keys (key name).1.1 (key name, (own name).tag, (own name).sealed) model.1 safeguard.1 request proof = true) ↔ yes) →
    ((linked Y provider key index).acceptsAll (allKeys Y provider key index (own, made)) model.1 safeguard.1 (name, (model.2, safeguard.2), request, proof)).run f = PMF.pure (decide yes) := fun k =>
  (run_acceptsAll (A := linked Y provider key index) f (run_decides ..) (run_decides ..) (run_verify ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 (by
    simp only [decide_eq_true_iff, Bool.and_eq_true, isSome_unit]; exact k)))
end Kits.Outers.ByKit
namespace OwnCounts.Proof
open _root_.KL.Keyed.Once _root_.KL.Keyed.Once.Kits _root_.KL.Keyed.Once.Kits.Proof
attribute [local irreducible] blake2b
section
variable {J : Final.Beside} (formed : J.FormedOnce) {made : J.Made} {kit room places tag sealed scoreClass} {model safeguard : (Fin (J.last + 1) → Sealed) × (Fin (J.last + 1) → Bytes)} {link request proof}
include formed
/-- Under seals that are taken and bytes that pack them, steps 5 and 7 at a room. -/
theorem atPacked {own} : let Y := Beside.outers J; let h := endRule.on blake2b; let rooms := J.sets kit; let Z := Y.outer kit
    let keys : Keyed.Kits.Outers.Held _ × Keyed.Kits.Outers.Held _ := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    Check.at h (rooms.sealing.take (⟨room, places⟩, tag) own) = some () → Z.own ⟨room, places⟩ sealed = own ∧ Z.once ⟨room, places⟩ sealed = Z.keys (made kit) ∧ Check.at h (Z.take ⟨room, places⟩ sealed) = some () →
    (((Check.at h (Keyed.Kits.Outers.checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (Keyed.Kits.Outers.checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧
        Keyed.Kits.Outers.ByKit.lastStep Y h keys kit ((⟨kit, room, places⟩, scoreClass), tag, own) model.1 safeguard.1 (some request) (.inr (link, proof)) = true) ↔
      (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (J.keeper (J.guardOf other))).1) ∧
        PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) (if other = kit then link else none)) ∧
      OnceAccepts (rooms.setup room) places tag sealed scoreClass (atKit kit model) (atKit kit safeguard) link request proof) := by
  intro Y h rooms Z keys taken packed
  have k := Keyed.Kits.Outers.ByKit.steps_iff (Y := Y) (h := h) (made := made) (model := model) (safeguard := safeguard) (link := link) (vk := ((⟨kit, room, places⟩, scoreClass), tag, own)) (request := request) (proof := proof)
    (packed := sealed) (fun _ => rfl) taken packed
  have same other l : Keyed.Kits.Outers.ByKit.Alone Y h made model safeguard other l = PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) l := rfl
  simp only [same] at k
  exact k.trans (and_congr_right fun all => (joined_iff (formed kit)).trans (and_iff_right (cut_ofPass ((if_pos rfl : (if kit = kit then link else none) = link) ▸ (all kit).2))))
/-- The same under the seals in any bytes of the right length. -/
theorem atBytes : let Y := Beside.outers J; let h := endRule.on blake2b; let rooms := J.sets kit; let first := rooms.setup 0; let n := (rooms.setup room).kernel.ownLength
    let keys : Keyed.Kits.Outers.Held _ × Keyed.Kits.Outers.Held _ := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    made kit = Once.Proof.unpack first.kernel n sealed → sealed.length = n + first.kernel.stampLength false + first.kernel.stampLength true →
    Check.at h (rooms.sealing.take (⟨room, places⟩, tag) (sealed.take n)) = some () → Check.at h (Beside.onceTakes J kit (made kit)) = some () →
    (((Check.at h (Keyed.Kits.Outers.checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (Keyed.Kits.Outers.checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧
        Keyed.Kits.Outers.ByKit.lastStep Y h keys kit ((⟨kit, room, places⟩, scoreClass), tag, sealed.take n) model.1 safeguard.1 (some request) (.inr (link, proof)) = true) ↔
      (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (J.keeper (J.guardOf other))).1) ∧
        PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) (if other = kit then link else none)) ∧
      OnceAccepts (rooms.setup room) places tag sealed scoreClass (atKit kit model) (atKit kit safeguard) link request proof) := by
  intro Y h rooms first n keys own long taken took
  have last : Check.at h (first.kernel.takePacked first.onceFrame n sealed) = some () := by
    rw [own] at took; rw [Guarded.takePacked, Check.at_bind, Check.at_guard, if_pos long]; exact took
  exact atPacked formed taken ⟨rfl, (congrArg first.kernel.keysOf own).symm, last⟩
end
section
variable {K : Keyed.Kits} {Y : K.Outers} {Key : Type} (key : Key → Y.seals.Place × ℕ)
theorem anyProvider (one other : Y.Made → K.Provider) (index model safeguards inner count) :
    let S := (Y.namedByKit one key index model safeguards inner count).simulator; let S' := (Y.namedByKit other key index model safeguards inner count).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem sameSteps (provider : Y.Made → K.Provider) (index model safeguards inner count) :
    let own := Y.namedByKit provider key index model safeguards inner count; let other := Y.named provider key index model safeguards inner count
    own.argument = other.argument ∧ own.extractor ≍ other.extractor ∧ own.simulator.toSimulator ≍ other.simulator.toSimulator := ⟨rfl, .rfl, .rfl⟩
end
variable [Lifetime]
theorem atKey {J : Final.Beside} (formed : J.FormedOnce) {Key : Type} (key : Key → (Beside.seals J).Place × ℕ) (rule : Beside.Rule J) :
    let A := Keyed.Kits.Outers.ByKit.linked (Beside.outers J) rule.onceProvider key (Beside.index J (Beside.roomOf key)); let h := endRule.on blake2b; let once kit := ((J.sets kit).setup 0).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name (model safeguard : (Fin (J.last + 1) → Sealed) × (Fin (J.last + 1) → Bytes)) link request proof,
      let kit := (key name).1.1; let setup := (J.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      (A.acceptsAll keys model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide ((∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (J.keeper (J.guardOf other))).1) ∧
            PassUnder ((J.sets other).setup 0) (once other) (atKit other model) (atKit other safeguard) (if other = kit then link else none)) ∧
          OnceAccepts setup (key name).1.2.2 made.tag ((J.sets kit).outer.pack (key name).1.2 made.sealed (once kit)) (key name).2 (atKit kit model) (atKit kit safeguard) link request proof)) := by
  intro A h once
  let Y := Beside.outers J; let I := Beside.index J (Beside.roomOf key); let P := rule.onceProvider
  refine ⟨Keyed.Kits.Outers.ByKit.allKeys Y P key I (I.evaluate h, once), Keyed.Kits.Outers.ByKit.allKeys_run (Y := Y) (provider := P) (key := key) (index := I) blake2b, fun name model safeguard link request proof => ?_⟩
  have taken := (Beside.index_honest (fun kit => (formed kit).1) (Beside.roomOf key) h name (key name).1.2.2).taken
  have k := atPacked formed (made := once) (scoreClass := (key name).2) (model := model) (safeguard := safeguard) (link := link) (request := request) (proof := proof)
    taken (Beside.oncePacks h _ (_, _) _ _ taken (Beside.onceHonest formed h (key name).1.1).2)
  intro kit setup made
  rw [← show I.evaluate h name = made from Beside.at_index (Beside.roomOf key) h name]
  exact Keyed.Kits.Outers.ByKit.run_all (Y := Y) (provider := P) (key := key) (index := I) (made := once) (model := model) (safeguard := safeguard) blake2b (I.evaluate h) name _ _ k
theorem relation_eq {pp : PublicParameters} (are : pp.AreKits) : pp.relation = Beside.relation are.beside pp.key := by
  unfold PublicParameters.relation Beside.relation
  congr 1
  · exact funext₂ fun m _ => funext₂ fun _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(are.each m.1).toAreRooms, v⟩⟩
  · exact funext₃ fun m _ _ => funext₃ fun _ _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(are.each m.1).toAreRooms, v⟩⟩
theorem rulesExist {copies} : Nonempty (OwnCounts.Rule copies) := ⟨fun _ passes => (Beside.rules passes.common fun _ _ _ _ _ => rfl).1.some⟩
open Klp.Rooms OneSetup in
theorem checkers_givePasses {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (read : ∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome)
    {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line} (runs : ∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i))
    (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) {links : Fin (last + 1) → ℕ} (yes : beside (List.ofFn fun kit => (lines kit 0, links kit)))
    (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Sets.Kept sets) (masters : Final.Beside.Masters sets (lines · 0)) (fewMasters : masters.count ≤ 16)
    (sealed : ∀ kit room, ∃ build, ((sets kit).setup room).SealedAllAs build) (indexed : ∀ kit guard, ((sets kit).setup 0).kernel.hasIndex guard = ((sets 0).setup 0).kernel.hasIndex guard)
    (noCollision : Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested}) (fewRooms : ∑ kit, ((sets kit).last + 1) ≤ 32) :
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ (∀ kit, 2 ^ 13 ≤ (lines kit 0).serves ∧ 1 ≤ (lines kit 0).links) ∧
      ∀ (requests : Fin (last + 1) → ℕ) turns, (∀ kit, 1 ≤ requests kit ∧ requests kit ≤ min (lines kit 0).serves (2 ^ 15)) → 1 ≤ turns → turns ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, masters.count, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩, masters.of, masters.keeper⟩,
          List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, requests kit, links kit⟩, turns⟩
        pp.Passes (∑ kit, (links kit + 1)) ∧ (Nonempty pp.Safeguards ∧ ∀ kit, ¬first kit 0) ∧ ∀ kit i, ∃ places,
          (¬first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request := by
  have lined kit i : ((sets kit).setup i).Lined (plans kit i) (first kit i) (lines kit i) := ⟨_, _, _, _, (read kit i).1, runs kit i⟩
  obtain ⟨one, ⟨w⟩⟩ : Sets.OneFrame sets ∧ Nonempty (Sets.Weights sets) := let ⟨_, _, _, k, _⟩ := Final.Beside.checkedOnMasters sets lined fit (fun kit => ⟨links kit, 0⟩) (fun _ => Nat.zero_le _) yes free kept masters; ⟨k.1, k.2.2.2.2⟩
  choose checked planned sized _ each using fun kit => Keyed.Rooms.checker_givesPasses (sets kit) (pinned kit) (spec kit) (parameters kit) (read kit) (runs kit) (fit kit) ⟨w.1 kit⟩
  refine ⟨checked, planned, sized, fun requests turns few some all => ?_⟩; intro pp
  have linked kit : links kit ≤ min (lines kit 0).links (2 ^ 15) := ((of_decide_eq_true yes).2 _ (List.mem_ofFn.2 ⟨kit, rfl⟩)).1
  replace each kit := each kit (requests kit) (links kit) (few kit).1 (le_min (le_min_iff.1 (few kit).2).1 ((le_min_iff.1 (few kit).2).2.trans (by have := Lifetime.least; omega))) (linked kit)
  have at' {α : Type} {d : α} (f : Fin (last + 1) → α) (kit : Fin (last + 1)) : (List.ofFn f).getD kit d = f kit := by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos kit.2]; rfl
  have par kit : (pp.kit kit).par = ⟨parameters kit, requests kit, links kit⟩ := at' (fun kit => (⟨parameters kit, requests kit, links kit⟩ : OneSetup.Par)) kit
  have e kit : pp.kit kit = ⟨⟨_, kinds kit, pinned kit, (sets kit).files, (sets kit).further, checked kit, first kit⟩, spec kit, parameters kit, requests kit, links kit⟩ :=
    congrArg₂ (fun a b => (⟨_, a, b⟩ : Keyed.Rooms.PublicParameters)) (at' spec kit) (par kit)
  have passes kit : (pp.kit kit).Passes := e kit ▸ (each kit).1
  have staffed : pp.Staffed := ⟨passes, ⟨w⟩⟩
  have frames i j (e : masters.of i = masters.of j) : ((sets i).files 0).schedules.guard.frame = ((sets j).files 0).schedules.guard.frame := masters.alike.elim (fun own => own e ▸ rfl) fun y => y.1 i j e
  have counts : (fun kit => (pp.kit kit).par.links) = links := funext fun kit => congrArg (·.links) (par kit)
  obtain ⟨alike, room⟩ := Final.Beside.checked staffed.site masters.of masters.keeper masters.keeps frames (first := (first · 0)) (fun kit => ⟨lined kit 0, planned kit 0⟩)
    (fun kit => (congrArg (·.requests) (par kit)).trans_le (few kit).2) ((congrArg (fun n : Fin (last + 1) → ℕ => beside (List.ofFn fun kit => (lines kit 0, n kit)) = true) counts).mpr yes)
  have are : pp.AreKits := ⟨staffed, masters.keeps, alike⟩
  have common : are.beside.Common := masters.alike.elim (Final.Beside.common_ofOwn (J := are.beside)) fun y =>
    Final.Beside.common_ofLines (J := are.beside) frames (first := (first · 0)) (fun kit => ⟨lined kit 0, planned kit 0⟩) y.2.1 y.2.2
  refine ⟨⟨are, ⟨List.length_ofFn, List.length_ofFn⟩, one, kept, common, room, ⟨some, all⟩, ⟨fewMasters, (congrArg (fun n : Fin (last + 1) → ℕ => ∑ kit, (n kit + 1)) counts).le⟩, kept.formedOnce indexed noCollision sealed, fewRooms⟩,
    ⟨⟨(Beside.spread common fun _ => (are.beside.site _).provider.tables.blank).choose⟩, fun kit => (Final.Rooms.Proof.sizes (passes kit).planned).1⟩, fun kit i => ?_⟩
  obtain ⟨places, takes, right⟩ := ((each kit).2 i).2
  refine ⟨places, takes, fun w s => ?_⟩
  obtain ⟨yes, request, a, b, wrong⟩ := right (w.1 kit) (s.1 kit)
  have is := (passes kit).toAreRooms; have is' := (each kit).1.toAreRooms
  exact ⟨fun c => let ⟨request, a, ⟨⟨_, valid⟩, verdict⟩, b⟩ := yes c; ⟨request, a, ⟨⟨is, valid⟩, fun bits m => ⟨is, (verdict bits m).2⟩⟩, b⟩, request, a, b, fun ⟨⟨_, valid⟩, verdict⟩ => wrong ⟨⟨is', valid⟩, fun bits m => ⟨is', (verdict bits m).2⟩⟩⟩
end OwnCounts.Proof
end KL.Keyed
