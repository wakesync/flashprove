-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequest.lean: soundness on requests with bits, for one setup and for rooms. Reply and bits lie in one game. -/
import KL.RequestSound
import KL.FinalOnceIndexedRooms
import KL.FinalSpecAlone
noncomputable section
namespace KL.OnRequest
open FlashProve VerifiableInference KL.Final KL.Ends
open scoped ENNReal
variable {A W S : Type} (V : Verifier A) (extractor : Commitment → QueryLog → Option W) (extractor' : A → QueryLog → Option S) (variants : List Token → List (List Token))
/-- Each record that passes the rule on accepted scores is near under the extracted weights. -/
def Verifier.RuleSound (Gaps : W → Line → (ℕ → ℤ) → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop := V.Always variants (fun told queryLog accepted => ∀ record : Record, record.Passes →
  record.Backed (fun prompt reply => ∃ key bits, accepted key ⟨prompt, reply, bits⟩) → ∃ weights ∈ extractor told.1 queryLog, record.Near (Gaps weights)) ε
/-- If the verifier has accepted each piece of a text, one pair of secrets makes all these requests hold, the marks are right, and each short run of prompt or reply lies within that part of one of them. -/
def Verifier.PiecesSound (Holds : V.Key → W → S → Request → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop := V.Always variants (fun told queryLog accepted =>
  ∀ start most prompt reply (said : List (V.Key × Request)), 3 ≤ most → let all := Chat.cut start most prompt reply; let asked (y : V.Key × Request) := request y.2.prompt y.2.reply
    List.Forall₂ (fun x y => Chat.IsPiece (1 < all.length) x (asked y) ∧ accepted y.1 y.2) all said →
    (∃ weights ∈ extractor told.1 queryLog, ∃ safeguard ∈ extractor' told.2 queryLog, ∀ y ∈ said, Holds y.1 weights safeguard y.2) ∧ (∀ y ∈ said, (asked y).piece ↔ most ≤ (Chat.bare start prompt).length + max reply.length 1) ∧
    ∀ run, run.length ≤ Chat.overlap most → (run <:+: Chat.bare start prompt → ∃ y ∈ said, run <:+: ((asked y).text.take (asked y).promptLength).tail) ∧ (run <:+: reply → ∃ y ∈ said, run <:+: (asked y).text.drop (asked y).promptLength)) ε
variable {V extractor extractor' variants} {H : V.Key → W → S → Request → Prop} {ε : ℕ → ℕ → ℝ≥0∞} (k : V.SoundForMany extractor extractor' H variants ε)
include k
theorem Verifier.SoundForMany.rule {Gaps} {Valid : W → _ → _ → Prop} (valid : ∀ k w s r, H k w s r → Valid w r.prompt r.reply) (near : ∀ w (R : Record), R.Passes → R.Backed (Valid w) → R.Near (Gaps w)) : V.RuleSound extractor variants Gaps ε :=
  Always.imp k fun _ _ _ all R yes backed => by
    obtain ⟨_, _, _, _, m⟩ := Ruled.someLine yes backed; obtain ⟨w, a, -⟩ := all _ _ m
    exact ⟨w, a, near w R yes fun x m s e => (backed x m s e).imp fun _ => And.imp_right fun ⟨_, _, y⟩ => by obtain ⟨_, a', _, -, t⟩ := all _ _ y; cases Option.mem_unique a a'; exact valid _ _ _ _ t⟩
theorem Verifier.SoundForMany.pieces : V.PiecesSound extractor extractor' variants H ε := Always.imp k fun _ _ _ h start most prompt reply said wide => by
  intro all asked f
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ (Chat.cut_several (start := start) (prompt := prompt) (reply := reply) wide).1
  obtain ⟨y, -, u⟩ := Chat.partner f m; obtain ⟨a, ha, b, hb, -⟩ := h _ _ u.2
  refine ⟨⟨a, ha, b, hb, fun y m => ?_⟩, fun y m => let ⟨_, _, k⟩ := Chat.partner f.flip m; k.1.2.2.2.trans (Chat.cut_several wide).2, fun l short => ⟨fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨_, -, k⟩ := Chat.partner f.flip m; obtain ⟨a', ha', b', hb', r⟩ := h _ _ k.2
    rwa [Option.mem_unique ha ha', Option.mem_unique hb hb']
  · obtain ⟨x, m, i⟩ := (Chat.cut_covers wide short).1 i; obtain ⟨y, m, k⟩ := Chat.partner f m
    exact ⟨y, m, by rwa [k.1.1, k.1.2.1, List.take_left]⟩
  · obtain ⟨x, m, i⟩ := (Chat.cut_covers wide short).2 i; obtain ⟨y, m, k⟩ := Chat.partner f m
    exact ⟨y, m, by rwa [k.1.1, k.1.2.1, List.drop_left]⟩
end KL.OnRequest
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest
open Final.Keyed.Proof (atCount counted_le plainly_ruled bareAt_le)
open Dsl (Inputs)
open scoped ENNReal NNRat Classical
attribute [local irreducible] PublicFiles.outer Rooms.outer
/-- At a score that allows no gap, each token of the reply is the one that the function draws. -/
theorem Setup.holds_atExactScore (setup : Setup) {weights safeguard score words reply bits} (exact : score % 7 = 0) (holds : setup.Holds weights safeguard ⟨score :: words, reply, bits⟩) :
    ∀ position (within : position < reply.length), setup.nextToken weights (words ++ reply.take position) = some reply[position] := (validOutput_atExactClass setup weights score exact words reply).1 holds.2.1
namespace OnRequests
variable (setup : Setup) (formed : setup.FormedOnce)
include formed
/-- **Many proofs**, each with its places, seals and links. -/
theorem soundnessForManyProofs (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants keyedErrorForMany :=
  Proof.holds_eq _ ▸ setup.follows.many (Proof.many few setup formed)
/-- **After a yes the request holds, reply and bits, for the extracted weights and safeguard; and both commitments bind.** -/
theorem soundness : setup.requestVerifier.Sound setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) keyedError ∧ Binds setup.commit setup.extractor keyedError ∧ Binds setup.commitSafeguard setup.safeguardExtractor keyedError :=
  ⟨(soundnessForManyProofs setup formed _ (by simp)).one, Keyed.Proof.binds setup⟩
/-- **Over the spec**: one proof, or many. The request is in the relation that the spec alone defines. -/
theorem soundnessOverTheSpec {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    let Holds (_ : setup.Places) (weights : setup.Weights) (safeguard : setup.Safeguard) (request : OnRequest.Request) := (setup.RunsAs weights inputs ∧ setup.Holds weights safeguard request) ∧
      inputs.Holds weights.tensors (safeguard.tensors weights) request.prompt request.reply request.bits
    setup.requestVerifier.Sound setup.extractor setup.safeguardExtractor Holds keyedError ∧
    ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor Holds variants keyedErrorForMany :=
  have k := overTheSpec setup read inputs tie
  have own w s (r : OnRequest.Request) (h : setup.Holds w s r) := (((theSpecsRelation setup read inputs tie w).2 s _ _ _ h.2.1.1 fun e => by have := h.1; rw [e] at this; cases this).1 h :)
  ⟨(soundness setup formed).1.imp fun _ w _ _ h => ⟨⟨k w, h⟩, own _ _ _ h⟩, fun variants few => (soundnessForManyProofs setup formed variants few).imp fun _ w _ _ h => ⟨⟨k w, h⟩, own _ _ _ h⟩⟩
variable (variants : List Token → List (List Token)) (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
/-- **Under 2^-120 a check, with its seal, the setup's error apart**, where the program's count on these files, which klv keep notes, is 15/2^124 or less. -/
theorem soundnessAtTheCount {ready} (kept : setup.ahead () = some ready) (counted : ready.credited setup.schedules ≤ 15 / 2 ^ 124) :
    setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants fun queries checks => queries / 2 ^ 128 + 31 * checks / 2 ^ 125 + 2 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + setupError :=
  Proof.holds_eq _ ▸ setup.follows.many ((Proof.within few setup formed (credited_ok (before_ok (Final.Proof.ahead_eq _ ▸ kept :)).1).1).fromOne fun _ _ => atCount counted)
/-- **No credit for work**: only queries that move the transcript are charged a round. The count with links is charged at every check. -/
theorem soundnessWithoutCredit {round total credited links} (counted : counts setup.schedules = some ((round, total), credited, links)) :
    setup.requestVerifier.SoundCounting setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants MovesState (keyedUnworked round (total + links)) := by
  open Once.Proof in
  obtain ⟨b, -, l⟩ := counts_ok counted
  have k := bareSpread id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (bareWatched (alone formed) (fun _ => ⟨_, _, b, l, le_rfl⟩) (fun c _ => c) id few)
  exact Proof.holds_eq _ ▸ setup.follows.counting (Right := Proof.Both setup) (counted_le (plainly_ruled (k.2 (setup.outer.bitCheckSome false) (⟨(), ·⟩) id (fun _ _ => true) (fun m x => (m.2, x)) (fun h c π => ⟨fun _ _ => rfl, rfl, fun y => (evaluate_bind ..).trans (funext fun _ =>
    congrArg (Option.map _ <| Option.bind · _) (Keyed.Proof.kept _).symm)⟩) _ _ _ fun _ _ _ _ _ _ _ w a g b u v => ⟨w, a, g, b, u, v⟩)) fun _ _ _ => bareAt_le)
/-- **An accepted reply that passes the client's bar is near the committed function's own.** -/
theorem soundness_atTheBar : setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor
    (fun _ weights safeguard asked => setup.Holds weights safeguard asked ∧ (Entry.Bar (request asked.prompt asked.reply) → Near setup weights asked.prompt asked.reply)) variants keyedErrorForMany :=
  (soundnessForManyProofs setup formed variants few).imp fun _ weights _ _ h => ⟨h, validOutput_near setup weights h.2.1⟩
/-- **A pass of the rule on accepted scores is true of the extracted weights.** -/
theorem soundnessOfTheRule : setup.requestVerifier.RuleSound setup.extractor variants setup.Gaps keyedErrorForMany :=
  (soundnessForManyProofs setup formed variants few).rule (Valid := setup.ValidOutput) (fun _ _ _ _ h => h.2.1) fun w _ y b => by simpa using Ruled.near y (at' := fun _ : Unit => ⟨setup, w⟩) b fun _ _ v => ⟨⟨(), v.1⟩, fun _ _ => v⟩
/-- The pieces of a text may lie in any batches, under any seals. -/
theorem pieces : setup.requestVerifier.PiecesSound setup.extractor setup.safeguardExtractor variants (fun _ => setup.Holds) keyedErrorForMany := (soundnessForManyProofs setup formed variants few).pieces
omit formed
/-- The files are picked knowing the public strings, before any other hash value. -/
theorem soundnessForPickedFiles (setup : Published → Setup) (formed : ∀ known, (setup known).FormedOnce) :
    SoundWhenPicked (fun known => (setup known).requestVerifier) (fun known => (setup known).extractor) (fun known => (setup known).safeguardExtractor) (fun known _ => (setup known).Holds) variants keyedErrorForMany := by
  simpa only [Proof.holds_eq] using OnRequest.picked (fun v => (setup v).follows) (Proof.picked (B := fun v => (setup v).outer.bitCheckSome false) (d := fun v => (setup v).extractor) (d' := fun v => (setup v).safeguardExtractor) (right := fun v => Proof.Both (setup v)) fun _ good => Proof.atString few _ (formed _) good)
end OnRequests

/-! ## Rooms -/

namespace Rooms.OnRequests
open Final.OnRequests.Proof Final.Once.Proof
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
include formed
/-- **Many proofs**, each with its room, places and seals. The rooms' errors don't add up. -/
theorem soundnessForManyProofs (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : rooms.requestVerifier.SoundForMany rooms.extractor rooms.safeguardExtractor rooms.Holds variants keyedErrorForMany :=
  holds_eqIn _ ▸ rooms.follows.many (manyRooms few rooms formed)
theorem soundness : rooms.requestVerifier.Sound rooms.extractor rooms.safeguardExtractor rooms.Holds keyedError ∧ Binds rooms.commit rooms.extractor keyedError ∧ Binds rooms.commitSafeguard rooms.safeguardExtractor keyedError :=
  ⟨(soundnessForManyProofs rooms formed _ (by simp)).one, Final.Keyed.Proof.binds (rooms.setup 0)⟩
/-- At each room the verifier is the room's own. -/
theorem verify_eq_room (told request) (proof : rooms.KeyedProof) (opening) :
    rooms.requestVerifier.verify told request (proof, opening) = (rooms.setup proof.1.1.1).requestVerifier.verify told request (((proof.1.1.2, proof.1.2), proof.2), opening) := by
  simp only [requestVerifier, PublicFiles.requestVerifier, Verifier.underRule, Paths.Outer.verifier, Paths.Outer.verifyRequest]
  rw [Once.Proof.batch_eq rooms formed]; rfl
/-- **Over the spec**, with its files, in all rooms. -/
theorem soundnessOverTheSpec {pin : rooms.Room → _} {texts : rooms.Room → _} {text tokens : rooms.Room → String} (read : ∀ room, (rooms.setup room).Read (pin room) (texts room) (some (text room)) (tokens room)) (inputs : rooms.Room → Inputs)
    (tie : ∀ room, (inputs room).Ties (rooms.setup room).schedules (rooms.setup room).layout (text room)) (oneSpec : ∀ room, (inputs room).spec = (inputs 0).spec ∧ (inputs room).read = (inputs 0).read) :
    let Holds (places : rooms.Places) (weights : rooms.Weights) (safeguard : rooms.Safeguard) (request : OnRequest.Request) := ((∀ room, (rooms.setup room).RunsAs (weights.at room) (inputs room)) ∧ rooms.Holds places weights safeguard request) ∧
      (inputs places.1).Holds (weights.at places.1).tensors ((safeguard.at places.1).tensors (weights.at places.1)) request.prompt request.reply request.bits
    rooms.requestVerifier.Sound rooms.extractor rooms.safeguardExtractor Holds keyedError ∧
    ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → rooms.requestVerifier.SoundForMany rooms.extractor rooms.safeguardExtractor Holds variants keyedErrorForMany :=
  have k (w : rooms.Weights) room := overTheSpec _ (read room) _ (tie room) (w.at room)
  have own m w s r (h : rooms.Holds m w s r) := Rooms.theSpecsRelation rooms read inputs tie oneSpec m.1 w s h.1 h.2.1 h.2.2
  ⟨(soundness rooms formed).1.imp fun _ w _ _ h => ⟨⟨k w, h⟩, own _ _ _ _ h⟩, fun variants few => (soundnessForManyProofs rooms formed variants few).imp fun _ w _ _ h => ⟨⟨k w, h⟩, own _ _ _ _ h⟩⟩
variable (variants : List Token → List (List Token)) (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
theorem soundnessAtTheCount (counted : ∀ room, ∃ ready : Klv.Ready, (rooms.setup room).ahead () = some ready ∧ ready.credited (rooms.setup room).schedules ≤ 15 / 2 ^ 124) :
    rooms.requestVerifier.SoundForMany rooms.extractor rooms.safeguardExtractor rooms.Holds variants fun queries checks => queries / 2 ^ 128 + 31 * checks / 2 ^ 125 + 2 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + setupError :=
  holds_eqIn _ ▸ rooms.follows.many ((withinRooms few rooms formed (Rooms.Proof.countedBy rooms counted)).fromOne fun _ _ => atCount le_rfl)
/-- At the counts of the worst room. -/
theorem soundnessWithoutCredit {round total} (counted : ∀ room, ∃ count ∈ counts (rooms.files room).schedules, count.1.1 ≤ round ∧ count.1.2 + count.2.2 ≤ total) :
    rooms.requestVerifier.SoundCounting rooms.extractor rooms.safeguardExtractor rooms.Holds variants MovesState (keyedUnworked round total) :=
  have k := bareSpread id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (bareWatched (Once.Proof.kin rooms formed) (fun i => let ⟨⟨⟨_, _⟩, _, _⟩, k, a, b⟩ := counted i; let ⟨⟨⟨x, y, z⟩, u⟩, _, l⟩ := counts_ok k
    ⟨_, _, ⟨⟨x.trans a, fun _ _ _ _ m => (y _ _ _ _ m).trans a, fun _ _ m => (z _ _ m).trans a⟩, u⟩, l, b⟩) (fun c _ => c) id few)
  holds_eqIn _ ▸ rooms.follows.counting (Right := BothIn rooms) (counted_le (plainly_ruled (k.2 (rooms.outer.bitCheckSome false) (pick rooms) id (fun _ _ => true) (fun m x => (m, x)) (fun h c π => let a := atRoom rooms formed h c π; ⟨a.1, rfl, a.2⟩) _ _ _ (found rooms))) fun _ _ _ => bareAt_le)
theorem soundness_atTheBar : rooms.requestVerifier.SoundForMany rooms.extractor rooms.safeguardExtractor (fun places weights safeguard asked => rooms.Holds places weights safeguard asked ∧
    ∀ room, (rooms.setup room).WellFormed asked.prompt asked.reply → Entry.Bar (request asked.prompt asked.reply) → Near (rooms.setup room) (weights.at room) asked.prompt asked.reply) variants keyedErrorForMany :=
  (soundnessForManyProofs rooms formed variants few).imp fun _ _ _ _ h => ⟨h, fun room fit => validOutput_near _ _ (h.2.1.2 room fit)⟩
theorem soundnessOfTheRule : rooms.requestVerifier.RuleSound rooms.extractor variants (fun weights line gap => ∃ room, (rooms.setup room).Gaps (Rooms.Weights.at weights room) line gap) keyedErrorForMany :=
  (soundnessForManyProofs rooms formed variants few).rule (Valid := rooms.ValidOutput) (fun _ _ _ _ h => h.2.1) fun w _ y b => Ruled.near y (at' := fun r => ⟨rooms.setup r, Rooms.Weights.at w r⟩) b fun _ _ => id
/-- The pieces of a text may lie in any rooms. -/
theorem pieces : rooms.requestVerifier.PiecesSound rooms.extractor rooms.safeguardExtractor variants rooms.Holds keyedErrorForMany := (soundnessForManyProofs rooms formed variants few).pieces
omit formed
theorem soundnessForPickedFiles {kinds : Published → ℕ → Bool} (rooms : ∀ known, Rooms (kinds known)) (formed : ∀ known, (rooms known).FormedOnce) :
    SoundWhenPicked (fun known => (rooms known).requestVerifier) (fun known => (rooms known).extractor) (fun known => (rooms known).safeguardExtractor) (fun known => (rooms known).Holds) variants keyedErrorForMany := by
  simpa only [holds_eqIn] using OnRequest.picked (fun v => (rooms v).follows) (Final.OnRequests.Proof.picked (B := fun v => (rooms v).outer.bitCheckSome false) (d := fun v => (rooms v).extractor) (d' := fun v => (rooms v).safeguardExtractor) (right := fun v => BothIn (rooms v)) fun _ good => roomsAtString few _ (formed _) good)
end Rooms.OnRequests
end KL.Final
