-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ResealTop.lean: the separators of KL/Reseal as step 2 of the single theorems with picked inputs: one setup, rooms, any keys, kits, shared commitments. The files name their indexes plainly (plainIndexes); sets also need OneText. -/
import KL.Reseal
import KL.PickedMet
import KL.PickedKeys
import KL.PickedSharedTop
noncomputable section
namespace KL.Final.Reseal
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Counted
local notation "Det" => DeterministicOracleAlgorithm
/-- Both commitments' bytes. -/
def sides (src : Sources) (files : PublicFiles) (text : String) : Det ((Bytes × Bytes × Bytes) × Bytes × Bytes × Bytes) := do
  pure (← side src files.schedules files.layout ((files.modelPart text).getD "") false, ← side src files.schedules files.layout ((files.part text).getD "") true)
theorem both_few {src text} {setup : Setup} (read : ∃ pin tokens, setup.Read pin src (some text) tokens) : Few (sides src setup text) 106 Any :=
  Counted.step (sides_few read ..) (fun _ _ => Counted.step (sides_few read ..) (fun _ _ => Counted.done trivial) (by decide)) (by decide)
/-- The same commit files and texts. -/
def Same (src src' : Sources) (a b : PublicFiles) (text text' : String) : Prop :=
  (∀ part < 2, (rolesOf part).map src = (rolesOf part).map src') ∧ (a.part text = b.part text' ∧ a.modelPart text = b.modelPart text') ∧ reading a.schedules a.layout = reading b.schedules b.layout
theorem beside {src src' text text'} {a b : PublicFiles} (alike : a.toFiles.Alike b.toFiles) (same : Same src src' a b text text') (h) : let x := (sides src' b text').evaluate h
    joined b.schedules x.1 x.2 ((batch src a.schedules text).evaluate h) = (separators src a text).evaluate h := by
  have y := Papers.once_kinds alike.programs alike.matrices; obtain ⟨u, v, -⟩ := alike.programs
  simp only [sides, separators, evaluate_bind, evaluate_pure, same.2.1.1, same.2.1.2]
  rw [side_congr false (same.1 _ (by decide)) u (by simp only [Tie.halfAt, u]; exact y.1) (congrFun same.2.2 _), side_congr true (same.1 _ (by decide)) v (by simp only [Tie.halfAt, v]; exact y.2) (congrFun same.2.2 _)]
  simp only [joined, moved, u, v]
/-- **One frame names one text**, short of a collision; so also for short and long bf16 on one commitment. -/
theorem oneText {a b : PublicFiles} {pin pin' src src' text text' tokens tokens'} (read : a.Read pin src (some text) tokens) (read' : b.Read pin' src' (some text') tokens') : let named := Option.map fun x : String => Says.digest x.toUTF8.toList
    (a.schedules.model.frame = b.schedules.model.frame → named (a.modelPart text) = named (b.modelPart text')) ∧ (a.schedules.guard.frame = b.schedules.guard.frame → named (a.part text) = named (b.part text')) :=
  ⟨fun e => congrArg some (Says.Last.digest (f := b.schedules.model.frame) (e ▸ show Says.Last a.schedules.model.frame _ from Final.Proof.weighing read _ rfl :) (Final.Proof.weighing read' _ rfl)), fun e => congrArg some (Says.Last.digest (e ▸ (Final.Proof.naming read).1.2 _ rfl :) ((Final.Proof.naming read').1.2 _ rfl))⟩
section
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (texts : rooms.Room → Sources) (text : rooms.Room → String)
/-- **For rooms**: the commitments' bytes once, and those of each batch. -/
def forRooms : Det rooms.Seal := do
  let x ← sides (texts 0) (rooms.setup 0) (text 0)
  let each ← Sets.inTurn fun room => batch (texts room) (rooms.files room).schedules (text room)
  pure ⟨x.1.1, x.2.1, x.1.2.1, x.2.2.1, (each · |>.1), (each · |>.2.1), (each · |>.2.2), moved (rooms.files 0).schedules (x.1.2.2, x.2.2.2)⟩
variable {rooms texts text}
theorem rooms_few (read : ∀ room, ∃ pin tokens, (rooms.setup room).Read pin (texts room) (some (text room)) tokens) : FewAlg (forRooms rooms texts text) (106 + (rooms.last + 1) * 65) Any :=
  FewAlg.bind (both_few (read 0)) (fun _ _ => (Keyed.Indexed.Proof.few_map _ (Picked.Kits.inTurn_few (c := fun _ => 65) fun room => batches_few (read room))).mono (fun _ => id) (by simp)) le_self_add
/-- Each room has its own separators. -/
theorem rooms_at (same : ∀ room, Same (texts room) (texts 0) (rooms.setup room) (rooms.setup 0) (text room) (text 0)) (h room) : ((forRooms rooms texts text).evaluate h).at room = (separators (texts room) (rooms.setup room) (text room)).evaluate h := by
  rw [← beside (rooms.alike room) (same room)]; simp only [forRooms, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq]; rfl
theorem seal_ext {x y : rooms.Seal} (e : ∀ room, x.at room = y.at room) : x = y := by
  cases x; cases y; simp only [Rooms.Seal.at, Seal.mk.injEq] at e; simp only [Rooms.Seal.mk.injEq, funext_iff, e, e 0, implies_true, and_self]
end
section
variable (J : Beside) (texts : ∀ kit, (J.sets kit).Room → Sources) (text : ∀ kit, (J.sets kit).Room → String)
/-- **For kits**: each as alone, with the frames of its masters. -/
def forKits : Det J.Seal := do
  let bytes ← Sets.inTurn fun kit => forRooms (J.sets kit) (texts kit) (text kit)
  pure ⟨fun kit => { bytes kit with frame := (bytes 0).frame, safeguardFrame := (bytes (J.keeper (J.guardOf kit))).safeguardFrame }, fun kit => ⟨rfl, by dsimp only; rw [J.keeps]⟩⟩
/-- The rooms of a kit have the same commit files, all kits one text of the model, and kits on one master one text of its block. -/
def OneText : Prop := ∀ kit, let first kit := (J.sets kit).setup 0; let other := J.keeper (J.guardOf kit)
  (∀ room, Same (texts kit room) (texts kit 0) ((J.sets kit).setup room) (first kit) (text kit room) (text kit 0)) ∧ (first kit).modelPart (text kit 0) = (first 0).modelPart (text 0 0) ∧ (first kit).part (text kit 0) = (first other).part (text other 0)
variable {J texts text} (read : ∀ kit room, ∃ pin tokens, ((J.sets kit).setup room).Read pin (texts kit room) (some (text kit room)) tokens)
include read in
theorem kits_few (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : FewAlg (forKits J texts text) 5472 Any :=
  (Keyed.Indexed.Proof.few_map _ (Picked.Kits.inTurn_few (c := fun kit => ((J.sets kit).last + 1) * 171) fun kit => (rooms_few (read kit)).mono (fun _ => id) (by omega))).mono (fun _ => id) (by rw [← Finset.sum_mul]; omega)
variable (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (same : OneText J texts text)
include one kept same
theorem kits_at (h kit room) : (((forKits J texts text).evaluate h).1 kit).at room = (separators (texts kit room) ((J.sets kit).setup room) (text kit room)).evaluate h := by
  obtain ⟨_, -, apart⟩ := kept
  have f : ((J.sets kit).files 0).schedules.guard.frame = _ := congrArg (·.2.2.2) (J.alike kit).2.1
  have e := apart ⟨kit, 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩ ⟨J.keeper (J.guardOf kit), 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩
    (Bridge.tied_eq (Final.Proof.tie ((J.sets kit).setup 0)) (Final.Proof.tie ((J.sets _).setup 0)) true f)
  let y kit := (forRooms (J.sets kit) (texts kit) (text kit)).evaluate h
  have frames kit : let T := ((J.sets kit).files 0).schedules; let Y := ((J.sets kit).files 0).layout
      (y kit).frame = reframed T.model.frame ((named ((((J.sets kit).setup 0).modelPart (text kit 0)).getD "")).evaluate h) ((digits (reading T Y false)).evaluate h) ∧
      (y kit).safeguardFrame = reframed T.guard.frame ((named ((((J.sets kit).setup 0).part (text kit 0)).getD "")).evaluate h) ((digits (reading T Y true)).evaluate h) := by
    simp only [y, forRooms, sides, side, evaluate_bind, evaluate_pure]; exact ⟨rfl, rfl⟩
  have a : (y 0).frame = (y kit).frame := by rw [(frames _).1, (frames _).1, one.frame kit, (same kit).2.1, Sets.Proof.reading one.frame one.noCollision kit 0]
  have b : (y (J.keeper (J.guardOf kit))).safeguardFrame = (y kit).safeguardFrame := by rw [(frames _).2, (frames kit).2, f, (same kit).2.2, e]; rfl
  rw [← rooms_at (same kit).1]; simp only [forKits, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq]
  exact congrArg₂ (fun a b => Rooms.Seal.at { y kit with frame := a, safeguardFrame := b } room) a b
theorem kits_meet (plain : ∀ kit room, plainIndexes ((J.sets kit).files room).schedules) (formed : J.FormedOnce) : let T : Picked.Kits.Texts J := ⟨texts, (some <| text · ·), read⟩
    (forKits J texts text).evaluate blake2b = J.own ∧ ∀ h, let bytes := (forKits J texts text).evaluate h
      (∀ kit room, (Once.tie (T.picked bytes kit room)).evaluate h = true) ∧ ∀ kit room, ((J.sets kit).sealed (bytes.1 kit) room).FormedOnce := by
  have k h kit room := passes (read kit room) (plain kit room) h
  simp only [← kits_at one kept same] at k
  exact ⟨Subtype.ext (funext fun kit => seal_ext fun room => (kits_at one kept same ..).trans ((atBlake (read kit room) (plain kit room)).trans (Picked.Rooms.Proof.own_at ..).symm)), fun h => ⟨fun kit room => (k h kit room).1, fun kit room => (k h kit room).2 ((formed kit).2 room).1⟩⟩
end
end KL.Final.Reseal
namespace KL.Picked
open KL.Final KL.Final.Reseal KL.Keyed KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing
open scoped Classical
variable [Lifetime]
namespace OneSetup
/-- **The sealer**: the separators of the files. -/
def resealer : Sealer 171 := fun pp => if passes : pp.Passes then ⟨separators pp.texts pp.files pp.statement, few (setup := passes.setup) ⟨_, _, passes.read⟩⟩ else ⟨.done noBytes, trivial⟩
/-- **It serves all files that pass** and name their indexes plainly (plainIndexes, which keep with a spec tests), at each hash function, and under BLAKE2b it writes their own bytes. -/
theorem resealer_serves {pp} (c : Checked pp) (plain : plainIndexes pp.files.schedules) : Admitted resealer pp ∧ (digests resealer pp).evaluate blake2b = (pp.files.own, true) := by
  have r : ∃ pin tokens, c.toPasses.setup.Read pin pp.texts (some pp.statement) tokens := ⟨_, _, c.read⟩
  have runs h : (digests resealer pp).evaluate h = ((separators pp.texts pp.files pp.statement).evaluate h, true) := by
    rw [digests, dif_pos c.toPasses, show resealer pp = _ from dif_pos c.toPasses, through_evaluate_bind, through_evaluate_bind]; exact Prod.ext rfl (Reseal.passes r plain h).1
  exact ⟨fun h => runs h ▸ ⟨c, rfl, (Reseal.passes r plain h).2 c.formed⟩, (runs _).trans (Prod.ext (atBlake r plain) rfl)⟩
/-- Under BLAKE2b all steps and the extractor are those whose verifier is klv pair's. -/
theorem resealer_atTheProgram (rules : Keyed.OneSetup.Rules) {pp} (c : Checked pp) (plain : plainIndexes pp.files.schedules) :
    let X := named inner rules pp ((digests resealer pp).evaluate blake2b); let Y := Once.OneSetup.named rules pp; X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  rw [(resealer_serves c plain).2, named, NamedAfter.ifPasses_pos (show Takes pp (pp.files.own, true) from ⟨c, rfl, c.formed⟩), show Once.OneSetup.named rules pp = _ from dif_pos ⟨c.toPasses, c.formed⟩]
  exact atOwnBytes ..
end OneSetup
namespace Rooms
def resealer : Sealer 2186 := fun pp are => if passes : pp.Passes then ⟨forRooms are.rooms (pp.pinned · |>.texts) (pp.pinned · |>.statement),
  (rooms_few (rooms := are.rooms) fun room => by exact ⟨_, _, (passes.stated room).read⟩).mono (fun _ => id) (by have := are.few; show 106 + (pp.last + 1) * 65 ≤ _; omega)⟩ else ⟨.done are.rooms.noBytes, trivial⟩
/-- **For rooms.** -/
theorem resealer_serves {pp} (c : Checked pp) (one : OneText pp) (plain : ∀ room, plainIndexes (pp.files room).schedules) : Admitted resealer pp ∧ (digests resealer pp).evaluate blake2b = (fun are => are.rooms.own, true) := by
  let rooms := c.toAreRooms.rooms
  have r room : ∃ pin tokens, (rooms.setup room).Read pin (pp.pinned room).texts (some (pp.pinned room).statement) tokens := ⟨_, _, (c.stated room).read⟩
  have e : resealer pp c.toAreRooms = _ := dif_pos c.toPasses
  have k h room := Reseal.passes (r room) (plain room) h; have own room := atBlake (r room) (plain room)
  simp only [← rooms_at (rooms := rooms) (texts := (pp.pinned · |>.texts)) (text := (pp.pinned · |>.statement)) one] at k own
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c.toPasses, e]
  exacts [⟨c, decide_eq_true fun i => (k h i).1, fun i => (k h i).2 (c.formed.2 i).1⟩, Prod.ext (funext fun _ => seal_ext fun i => (own i).trans (Proof.own_at ..).symm) (decide_eq_true fun i => (k _ i).1)]
theorem resealer_atTheProgram (rule : Keyed.Rooms.Rule) {pp} (c : Checked pp) (one : OneText pp) (plain : ∀ room, plainIndexes (pp.files room).schedules) :
    let X := named inner rule pp ((digests resealer pp).evaluate blake2b); let Y := Once.Rooms.named rule pp; X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  have k := resealer_serves c one plain; have takes := k.1 blake2b
  rw [k.2] at takes ⊢
  rw [named, NamedAfter.ifPasses_pos takes, show Once.Rooms.named rule pp = _ from dif_pos ⟨c.toPasses, c.formed⟩]
  exact atOwnBytes ..
end Rooms
namespace Any
variable (most : ℕ)
def forKeys (pp : Keyed.Any.PublicParameters) (are : pp.AreKeys) : DeterministicOracleAlgorithm are.keys.Seal := do
  let x ← sides (pp.pinned 0).texts (pp.publicFiles pp.base) (pp.pinned 0).statement
  let each ← (numbers most pp).mapM fun name : pp.Name => do pure (name.1, ← batch (pp.pinned name).texts (pp.files name).schedules (pp.pinned name).statement)
  pure ⟨x.1.1, x.2.1, x.1.2.1, x.2.2.1, (each.lookup ·.1 |>.getD default |>.1), (each.lookup ·.1 |>.getD default |>.2.1), (each.lookup ·.1 |>.getD default |>.2.2), Reseal.moved (pp.files 0).schedules (x.1.2.2, x.2.2.2)⟩
def resealer : Sealer (106 + 65 * most) := fun pp are => if passes : pp.Passes then ⟨forKeys most pp are, have := Proof.fewNumbers (most := most) (pp := pp)
  Counted.step (both_few (setup := passes.keys.setup pp.base) ⟨_, _, (passes.stated _).read⟩) (fun _ _ => Counted.step (few_le (few_mapM (c := 65) fun i _ => Counted.step (batches_few (setup := passes.keys.setup i) ⟨_, _, (passes.stated i).read⟩)
    (fun _ _ => Counted.done trivial) le_rfl) (show (numbers most pp).length * 65 ≤ 65 * most by omega)) (fun _ _ => Counted.done trivial) (by omega)) (by omega)⟩ else ⟨.done (own are.keys), trivial⟩
variable {most}
/-- **For any keys**, up to a bound on their numbers. -/
theorem resealer_serves {pp} (c : Checked most pp) (one : OneText pp) (plain : ∀ name : pp.Name, plainIndexes (pp.files name).schedules) :
    Admitted most (resealer most) pp ∧ (digests most (resealer most) pp).evaluate blake2b = (fun are : pp.AreKeys => own are.keys, true) := by
  let keys := c.toAreKeys.keys
  have r i : ∃ pin tokens, (keys.setup i).Read pin (pp.pinned i).texts (some (pp.pinned i).statement) tokens := ⟨_, _, (c.stated i).read⟩
  have e : resealer most pp c.toAreKeys = _ := dif_pos c.toPasses
  have each h i : ((forKeys most pp c.toAreKeys).evaluate h).at i = (separators (pp.pinned i).texts (keys.setup i) (pp.pinned i).statement).evaluate h := by
    refine .trans ?_ (beside (keys.alike i) (one i) h); simp only [forKeys, evaluate_bind, evaluate_pure, evaluate_mapM, Final.Keys.Seal.at]; rw [Proof.found _ (Proof.listed (c.small i))]; rfl
  have ext {x y : keys.Seal} (e : ∀ i, x.at i = y.at i) : x = y := by
    cases x; cases y; simp only [Final.Keys.Seal.at, Seal.mk.injEq] at e; simp only [Final.Keys.Seal.mk.injEq, funext_iff, e, e pp.base, implies_true, and_self]
  have k h i := Reseal.passes (r i) (plain i) h; have mine i := atBlake (r i) (plain i)
  simp only [← each] at k mine
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c.toPasses _ c.small, e]
  exacts [⟨c, decide_eq_true fun i => (k h i).1, fun i => (k h i).2 (c.formed.2 i).1⟩, Prod.ext (funext fun _ => ext fun i => (mine i).trans (Proof.own_at ..).symm) (decide_eq_true fun i => (k _ i).1)]
end Any
variable {copies : ℕ}
namespace Kits
def resealer : Sealer 5472 := fun pp are => if few : ∑ kit, ((pp.kit kit).last + 1) ≤ 32 then
  ⟨forKits are.beside (pinned are).texts fun kit room => ((pp.kit kit).pinned room).statement, kits_few (pinned are).read few⟩ else ⟨.done are.beside.noBytes, trivial⟩
/-- **For kits with one count.** -/
theorem resealer_serves {pp} (c : Checked copies pp) (one : OneText pp) (plain : ∀ kit room, plainIndexes ((pp.kit kit).files room).schedules) :
    Admitted copies resealer pp ∧ (digests copies resealer pp).evaluate blake2b = (fun are => are.beside.own, true) := by
  obtain ⟨own, all⟩ := kits_meet (pinned c.toAreKits).read c.oneFrame c.kept one plain c.formed
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c, show resealer pp c.toAreKits = _ from dif_pos c.rooms]
  exacts [⟨c, decide_eq_true (all h).1, (all h).2⟩, Prod.ext (funext fun _ => own) (decide_eq_true (all _).1)]
end Kits
namespace Shared
def resealer : Sealer 5472 := fun pp are => if few : ∑ kit, ((pp.kit kit).last + 1) ≤ 32 then
  ⟨forKits are.beside (pinned are).texts fun kit room => ((pp.kit kit).pinned room).statement, kits_few (pinned are).read few⟩ else ⟨.done are.beside.noBytes, trivial⟩
/-- **For kits that share a commitment.** -/
theorem resealer_serves {order pp} (c : Checked copies order pp) (one : OneText pp) (plain : ∀ kit room, plainIndexes ((pp.kit kit).files room).schedules) :
    Admitted copies order resealer pp ∧ (digests copies order resealer pp).evaluate blake2b = (fun are => are.beside.own, true) := by
  obtain ⟨own, all⟩ := kits_meet (pinned c.once.toAreKits).read c.once.oneFrame c.once.kept one plain c.once.formed.2.1
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c, show resealer pp c.once.toAreKits = _ from dif_pos c.once.rooms]
  exacts [⟨c, decide_eq_true (all h).1, (all h).2⟩, Prod.ext (funext fun _ => own) (decide_eq_true (all _).1)]
end Shared
end KL.Picked
