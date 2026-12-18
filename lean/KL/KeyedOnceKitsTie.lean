-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsTie.lean: steps 5 and 7 for kits under commit keys, kit by kit, against the Lean verifier under all keys and the program's answer. -/
import KL.KeyedOnceKitsGame
import KL.KeyedTopKits
import KL.OnceSchemeTie
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Top (atKit linkAt CutAtHeads cutAtHeads proofOfFiles)
open Quick.Run (L)
open Keyed.Proof.Sound
open scoped ENNReal Classical
namespace Kits.Outers
variable {K : Kits} (Y : K.Outers) (h : Hash) (made : Y.Made) (model safeguard : (K.Kit → Sealed) × (K.Kit → Bytes)) (link : Option (Kits.Proof.Links K))
/-- A kit's one-time files and link pass under the keys of these indexes. -/
def Alone (kit : K.Kit) : Prop := let M := K.modes kit; let keys := (Y.outer kit).keys (made kit)
  (Check.at h (Once.checkUnder M.model M.randomString keys.1 (model.1 kit) (model.2 kit)) = some () ∧ Check.at h (Once.checkUnder (K.part kit) M.randomString keys.2 (safeguard.1 kit) (safeguard.2 kit)) = some ()) ∧
  ∀ l ∈ linkAt kit link, Check.at h (Once.checkLinks (K.part kit) keys (model.1 kit) (safeguard.1 kit) l.1 l.2) = some ()
variable {Y h made model safeguard link}
/-- All kits' files pass alone, and the key's kit takes the joined files under bytes that pack these seals. -/
theorem Proof.steps_iff (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {request proof packed} : let kit := vk.1.1.1; let Z := Y.outer kit
    let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    Check.at h (Z.inner.take (vk.1.1.2, vk.2.1) vk.2.2) = some () → Z.own vk.1.1.2 packed = vk.2.2 ∧ Z.once vk.1.1.2 packed = Z.keys (made kit) ∧ Check.at h (Z.take vk.1.1.2 packed) = some () →
    (((Check.at h (checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧ Proof.lastStep Y h keys vk model.1 safeguard.1 (some request) (.inr (link, proof)) = true) ↔
      (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (K.leader other)).1) ∧ Y.Alone h made model safeguard link other) ∧
      Once.Joined Z (K.part kit) (K.Fits kit) h (vk.1.1.2, vk.2.1) packed vk.1.2 (atKit kit model) (atKit kit safeguard) (linkAt kit link) request proof) := by
  intro kit Z keys taken ⟨a, b, c⟩
  rw [Once.Proof.joined_iff (has kit), Proof.model_iff, Proof.safeguards_iff, Proof.lastStep_iff]; dsimp only; rw [a, b]
  refine ⟨fun ⟨⟨m, g⟩, linked, last⟩ => ?_, fun ⟨all, _, _, _, last⟩ => ⟨⟨fun j => ⟨(all j).1.1, (all j).2.1.1⟩, fun j => ⟨(all j).1.2, (all j).2.1.2⟩⟩, fun l e => Proof.links_iff.2 fun j => (all j).2.2 _ (Option.mem_map_of_mem _ e), ?_⟩⟩
  · have alone j : Y.Alone h made model safeguard link j := ⟨⟨(m j).2, (g j).2⟩, fun _ e => let ⟨l, u, v⟩ := Option.map_eq_some_iff.1 e; v ▸ Proof.links_iff.1 (linked l u) j⟩
    refine ⟨fun j => ⟨⟨(m j).1, (g j).1⟩, alone j⟩, ⟨taken, c⟩, (alone kit).1, (alone kit).2, ?_⟩
    cases link <;> exact last
  · cases link <;> exact last
theorem Proof.allKeys_run {provider Key} {key : Key → Y.seals.Place × ℕ} {index} (f) : (Y.ahead provider key index).linking.argument.index.run f =
    .pure (some (Proof.allKeys Y provider key index (index.evaluate (endRule.on f), fun kit => (Y.outer kit).make.evaluate (endRule.on f)))) := by
  rw [Proof.index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind, Once.Proof.both_eq, Proof.make_eq]; rfl
/-- Steps 5 and 7 under the keys of any indexes. -/
theorem Proof.run_all {provider Key} {key : Key → Y.seals.Place × ℕ} {index} (f) (own : Key → Paths.Indexed Y.Tag) (name request proof) {yes : Prop} {_ : Decidable yes} : let h := endRule.on f
    let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    (((Check.at h (checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧
      Proof.lastStep Y h keys (key name, (own name).tag, (own name).sealed) model.1 safeguard.1 request proof = true) ↔ yes) →
    ((Y.ahead provider key index).linking.argument.acceptsAll (Proof.allKeys Y provider key index (own, made)) model.1 safeguard.1 (name, (model.2, safeguard.2), request, proof)).run f = PMF.pure (decide yes) := fun k =>
  (run_acceptsAll (A := (Y.ahead provider key index).linking.argument) f (run_decides ..) (run_decides ..) (Proof.run_verify ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 (by
    simp only [decide_eq_true_iff, Bool.and_eq_true, isSome_unit]; exact k)))
end Kits.Outers
namespace Once.Kits
/-- With BLAKE2b, both one-time files and both files of the link, if any, pass alone under the keys of these indexes. -/
def PassUnder (files : PublicFiles) (once : Stamps) (model safeguard : Sealed × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) : Prop := let modes := files.protocols; let hash := endRule.on blake2b; let keys := files.kernel.keysOf once
  (Check.at hash (checkUnder modes.model modes.randomString keys.1 model.1 model.2) = some () ∧ Check.at hash (checkUnder files.safeguardPart modes.randomString keys.2 safeguard.1 safeguard.2) = some ()) ∧
  ∀ l ∈ link, Check.at hash (checkLinks (modes := modes) files.safeguardPart keys model.1 safeguard.1 l.1 l.2) = some ()
attribute [local irreducible] blake2b
namespace Proof
theorem accepts_iff {files : PublicFiles} {places tag sealed scoreClass model safeguard link request proof} : OnceAccepts files places tag sealed scoreClass model safeguard link request proof ↔
    let prompt := scoreClass :: request.words; let joined client : files.outer.Proof := ((places, tag), sealed, { whole model safeguard proof with client }, linkFiles link)
    files.WellFormed prompt request.reply ∧ (Check.at (endRule.on blake2b) (files.outer.check false model.1.1 prompt request.reply (joined proof.client))).isSome = true ∧
      ∀ bits ∈ request.bits, (Check.at (endRule.on blake2b) (files.outer.readSome (model.1.1, safeguard.1.1) (joined []) proof.evidence)).bind (·.lookup (number ((proof.client.drop 1).take 4))) = some bits := by
  unfold OnceAccepts; dsimp only; rw [Once.Proof.verifier_eq]
  refine and_congr .rfl (and_congr .rfl (forall₂_congr fun _ _ => ?_))
  unfold PublicFiles.onceBitCheckSome; exact Once.Proof.reads_iff files.outer blake2b _ ((places, tag), sealed, whole model safeguard proof, linkFiles link) ..
/-- At a room: the files are cut at the heads of room 0, and OnceAccepts holds. -/
theorem joined_iff {kinds} {rooms : Final.Rooms kinds} (formed : rooms.FormedOnce) {room places tag sealed scoreClass model safeguard link request proof} :
    Joined (modes := Indexed.Rooms.modes rooms) (place := Indexed.Rooms.place rooms) rooms.outer (rooms.setup 0).safeguardPart (fun m => (rooms.setup m.1).WellFormed) (endRule.on blake2b) (⟨room, places⟩, tag) sealed scoreClass model safeguard link request proof ↔
      CutAtHeads (rooms.setup 0) model safeguard link ∧ OnceAccepts (rooms.setup room) places tag sealed scoreClass model safeguard link request proof := by
  refine and_congr .rfl (.trans ?_ accepts_iff.symm)
  exact and_congr .rfl (and_congr (iff_of_eq (congrArg (fun x => (Check.at _ (x >>= _)).isSome = true) (Final.Rooms.Once.Proof.batch_eq rooms formed ..)))
    (forall₂_congr fun _ _ => iff_of_eq (congrArg (fun x => (Check.at _ (x >>= _)).bind _ = _) (Final.Rooms.Once.Proof.batch_eq rooms formed ..))))
theorem long {M W G : Type} {modes : Modes M W G ℕ} {part : Committed modes.Name G} {h keys model safeguard l} (yes : Check.at h (checkLinks part keys model safeguard (Prod.fst l) l.2) = some ()) :
    l.1.1.length = headLength modes.model ∧ l.1.2.length = headLength part := let k := Once.Proof.links_iff.1 yes; ⟨Once.Proof.linked_long k.1, Once.Proof.linked_long k.2⟩
theorem cut_ofPass {files : PublicFiles} {once model safeguard link} (yes : PassUnder files once model safeguard link) : CutAtHeads files model safeguard link :=
  ⟨⟨(Once.Proof.under_iff.1 yes.1.1).1.2, (Once.Proof.under_iff.1 yes.1.2).1.2⟩, fun l m => long (yes.2 l m)⟩
/-- On the program's files, however they are cut, OnceAccepts is the program's answer. -/
theorem answered [reads : SlotsRead] {files first : PublicFiles} {tag sealed c c' bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer files tag sealed c c' bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer) {places} (read : files.readPlaces bytes = some places) {i scoreClass : ℕ} {words reply file}
    (client : clients[i]? = some (scoreClass :: words, reply, file)) (fit : files.WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false)
    {model safeguard link} (cuts : (model, safeguard, link) = cutAtHeads first c c' shared links) {tag' sealed'} (u : tag' = tag) (v : sealed' = L sealed) :
    OnceAccepts files places tag' sealed' scoreClass model safeguard link ⟨words, reply, bits⟩ { proofOfFiles shared file with evidence := evidence.map L } ↔
      answer.1.getD i false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b := by
  cases cuts; subst u v; let cuts := cutAtHeads first c c' shared links; unfold Final.Once.Answer at k; rw [read] at k
  have e : whole cuts.1 cuts.2.1 { proofOfFiles shared file with evidence := evidence.map L } = shared.files c' file := by simp only [whole, cuts, cutAtHeads, cut, List.take_append_drop]; rfl
  have e' : linkFiles cuts.2.2 = Links.files (links.map (·.1), links.map (·.2)) := by cases links <;> simp [linkFiles, cuts, cutAtHeads, Links.files]
  have one : answer.1.getD i false = onceVerifier files c (scoreClass :: words) reply ((places, tag'), L sealed, shared.files c' file, Links.files (links.map (·.1), links.map (·.2))) := by
    rw [k.1, List.getD_eq_getElem?_getD, List.getElem?_map, client, Option.map_some, Option.getD_some]
  have two b (m : b ∈ bits) := by
    have w := congrFun k.2 (number (((L file).drop 1).take 4))
    rw [some' (Option.isSome_of_mem m), cond_false] at w; unfold Final.Once.bitsReadOfSome at w
    exact (Keyed.Top.Proof.reads.trans Option.bind_eq_some_iff.symm).symm.trans (iff_of_eq (congrArg (· = some (places, b)) w))
  unfold OnceAccepts; dsimp only; erw [e, e', ← one]
  exact ⟨fun y => ⟨y.2.1, fun b m => (two b m).2 (y.2.2 b m)⟩, fun y => ⟨fit, y.1, fun b m => (two b m).1 (y.2 b m)⟩⟩
/-- After a yes in a room, the files that are cut at the heads of room 0 are long enough. -/
theorem cut_ofAccepts {kinds} {rooms : Final.Rooms kinds} (formed : rooms.FormedOnce) {room places tag sealed scoreClass c c' shared links model safeguard link request proof}
    (cuts : (model, safeguard, link) = cutAtHeads (rooms.setup 0) c c' shared links) (yes : OnceAccepts (rooms.setup room) places tag sealed scoreClass model safeguard link request proof) : CutAtHeads (rooms.setup 0) model safeguard link := by
  obtain ⟨_, batch, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (isSome_unit.1 (accepts_iff.1 yes).2.1))
  replace batch := (congrArg (Check.at _) (Final.Rooms.Once.Proof.batch_eq rooms formed _ ((⟨room, places⟩, tag), _))).trans batch
  obtain ⟨a, b⟩ := Once.Proof.cut_of_batch (modes := Indexed.Rooms.modes rooms) (place := Indexed.Rooms.place rooms) (Y := rooms.outer) (part := (rooms.setup 0).safeguardPart) rfl batch
  cases cuts
  simp only [whole, cut, List.take_append_drop] at a
  refine ⟨a, fun _ m => ?_⟩
  obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
  have x := b.1 _ rfl; have y := b.2 _ rfl
  simp only [List.take_append_drop] at x y; exact ⟨x, y⟩
/-- After a yes on files that are cut at their heads, all seals in the bytes are taken and the one-time files pass alone under them. -/
theorem passes_ofAccepts {kinds} {rooms : Final.Rooms kinds} (formed : rooms.FormedOnce) {room places tag sealed scoreClass model safeguard link request proof} (cuts : CutAtHeads (rooms.setup 0) model safeguard link)
    (yes : OnceAccepts (rooms.setup room) places tag sealed scoreClass model safeguard link request proof) :
    let first := rooms.setup 0; let n := (rooms.setup room).kernel.ownLength; let once := Once.Proof.unpack first.kernel n sealed; let h := endRule.on blake2b
    (sealed.length = n + first.kernel.stampLength false + first.kernel.stampLength true ∧ Check.at h ((rooms.setup room).sealing.take (places, tag) (sealed.take n)) = some () ∧
      Check.at h (takeBoth (first.kernel.takeOnce first.onceFrame) once) = some ()) ∧ PassUnder first once model safeguard link := by
  have k := (Once.Proof.joined_iff (modes := Indexed.Rooms.modes rooms) (part := (rooms.setup 0).safeguardPart) rfl).1 ((joined_iff formed).2 ⟨cuts, yes⟩)
  refine ⟨⟨?_, k.1.1, (Once.Proof.unpacks ..).2 k.1.2⟩, k.2.1, k.2.2.1⟩
  obtain ⟨_, long, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans k.1.2)
  rw [Check.at_guard] at long; exact (Option.ite_none_right_eq_some.1 long).1
variable {J : Final.Beside} (formed : J.FormedOnce) {made : J.Made} {kit room places tag sealed scoreClass} {model safeguard : (Fin (J.last + 1) → Sealed) × (Fin (J.last + 1) → Bytes)} {link request proof}
include formed
/-- Under seals that are taken, steps 5 and 7 at a room. -/
theorem atRoom : let Y := Beside.outers J; let h := endRule.on blake2b; let rooms := J.sets kit
    let keys : Keyed.Kits.Outers.Held _ × Keyed.Kits.Outers.Held _ := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    Check.at h (rooms.sealing.take (⟨room, places⟩, tag) sealed) = some () → Check.at h (Beside.onceTakes J kit (made kit)) = some () →
    (((Check.at h (Keyed.Kits.Outers.checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (Keyed.Kits.Outers.checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧
        Keyed.Kits.Outers.Proof.lastStep Y h keys ((⟨kit, room, places⟩, scoreClass), tag, sealed) model.1 safeguard.1 (some request) (.inr (link, proof)) = true) ↔
      (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (J.keeper (J.guardOf other))).1) ∧ PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) (linkAt other link)) ∧
      OnceAccepts (rooms.setup room) places tag (rooms.outer.pack ⟨room, places⟩ sealed (made kit)) scoreClass (atKit kit model) (atKit kit safeguard) (linkAt kit link) request proof) := by
  intro Y h rooms keys taken took
  have k := Keyed.Kits.Outers.Proof.steps_iff (Y := Y) (h := h) (made := made) (model := model) (safeguard := safeguard) (link := link) (vk := ((⟨kit, room, places⟩, scoreClass), tag, sealed)) (request := request) (proof := proof)
    (fun _ => rfl) taken (Beside.oncePacks h kit (⟨room, places⟩, tag) sealed _ taken took)
  have same other : Y.Alone h made model safeguard link other = PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) (linkAt other link) := rfl
  simp only [same] at k
  exact k.trans (and_congr_right fun all => (joined_iff (formed kit)).trans (and_iff_right (cut_ofPass (all kit).2)))
/-- The same under the seals in any bytes of the right length. -/
theorem atBytes : let Y := Beside.outers J; let h := endRule.on blake2b; let rooms := J.sets kit; let first := rooms.setup 0; let n := (rooms.setup room).kernel.ownLength
    let keys : Keyed.Kits.Outers.Held _ × Keyed.Kits.Outers.Held _ := (fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((Y.outer kit).keys (made kit)).2)
    made kit = Once.Proof.unpack first.kernel n sealed → sealed.length = n + first.kernel.stampLength false + first.kernel.stampLength true →
    Check.at h (rooms.sealing.take (⟨room, places⟩, tag) (sealed.take n)) = some () → Check.at h (Beside.onceTakes J kit (made kit)) = some () →
    (((Check.at h (Keyed.Kits.Outers.checkModel keys.1 model.1 model.2) = some () ∧ Check.at h (Keyed.Kits.Outers.checkSafeguards keys.2 safeguard.1 safeguard.2) = some ()) ∧
        Keyed.Kits.Outers.Proof.lastStep Y h keys ((⟨kit, room, places⟩, scoreClass), tag, sealed.take n) model.1 safeguard.1 (some request) (.inr (link, proof)) = true) ↔
      (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (J.keeper (J.guardOf other))).1) ∧ PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) (linkAt other link)) ∧
      OnceAccepts (rooms.setup room) places tag sealed scoreClass (atKit kit model) (atKit kit safeguard) (linkAt kit link) request proof) := by
  intro Y h rooms first n keys own long taken took
  have last : Check.at h (first.kernel.takePacked first.onceFrame n sealed) = some () := by
    rw [own] at took; rw [Guarded.takePacked, Check.at_bind, Check.at_guard, if_pos long]; exact took
  have k := Keyed.Kits.Outers.Proof.steps_iff (Y := Y) (h := h) (made := made) (model := model) (safeguard := safeguard) (link := link) (vk := ((⟨kit, room, places⟩, scoreClass), tag, sealed.take n)) (request := request) (proof := proof)
    (packed := sealed) (fun _ => rfl) taken ⟨rfl, (congrArg first.kernel.keysOf own).symm, last⟩
  have same other : Y.Alone h made model safeguard link other = PassUnder ((J.sets other).setup 0) (made other) (atKit other model) (atKit other safeguard) (linkAt other link) := rfl
  simp only [same] at k
  exact k.trans (and_congr_right fun all => (joined_iff (formed kit)).trans (and_iff_right (cut_ofPass (all kit).2)))
end Proof
end Once.Kits
end KL.Keyed
