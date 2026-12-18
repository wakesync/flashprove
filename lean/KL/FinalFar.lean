-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalFar.lean: one model for short and long requests in bf16, with fixed positions; the function's own replies are scored exact. -/
import KL.FinalFull
import KL.FinalRoomsServe
import KL.FarPair
import KL.TurnHolds
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
theorem Proof.suits [Intake] {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (plain : ∀ depth dial, setup.layout.lineup ≠ .menu depth dial) : Says.suits setup.schedules setup.layout text := by
  have r := read.stated; split_ifs at r with y
  · exact (of_decide_eq_true y).2.elim (fun a => (of_decide_eq_true a).2.1) fun a => by
      have := (Bool.and_eq_true_iff.1 a).2; rw [Says.Menu.suits] at this; split at this; exacts [absurd ‹_› (plain _ _), nomatch this]
  obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e)
  unfold Says.Further.takes at b; rw [if_neg (by split; exacts [absurd ‹_› (plain _ _), nofun])] at b; exact (of_decide_eq_true b).2.1.1
theorem Proof.placed {T L text} (suits : Says.suits T L text) {Z b e} (floats : L.lineup.framed.core = .exact Z b e 0) (paired : L.lineup.afar ∨ Z.bound) {P} (m : P ∈ pair T L) {w} (F : P.branch.Format w) :
    (∃ X : Far.Whole, X.Z = Z ∧ P.logits = if L.lineup.afar then X.logits else X.near.logits) ∧ ∀ i < Z.layers, let N := Bf16.numbers w i; Far.Paired Z N ∧ Far.Placed Z N i ∧
      (Z.fixes ≠ [] → ¬Z.isFar i → ∃ r ∈ Z.rows, r.position ≠ .none ∧ Says.Fix.Turns r.position (.inverseRoot 128) none N Z.turns) := by
  have f := (of_decide_eq_true suits).2.2
  have use {X : Bf16.Whole} (F : X.Format w) (bound : X.Z.bound) (few : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100) (formed : Says.Words.formed X.Z) (i) (hi : i < X.Z.layers) :=
    have k := (of_decide_eq_true formed).2
    And.intro (Far.paired F hi bound few) (And.intro (Far.placed_of F hi bound k.1) fun fixes (near : ¬X.Z.isFar i) => show ∃ r ∈ X.Z.rows, r.position ≠ .none ∧ Says.Fix.Turns r.position (.inverseRoot 128) none (Bf16.numbers w i) X.Z.turns by
      obtain ⟨r, -, m, t⟩ := F.turns hi fixes (near ·.2) k.2 k.1
      have u := (of_decide_eq_true k.2 fixes).1 bound r m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (id m)
      have v := (Says.Fix.Row.read_known _).2 u.1
      exact ⟨_, m, u.1, by rwa [Says.Fix.Row.scale, if_pos v.1, u.2, v.2] at t⟩)
  simp only [pair, pairAt, Bridge.Setup.members] at m
  revert floats paired f m; generalize L.lineup = U; cases U <;> rintro ⟨⟩ paired m f <;> cases List.mem_singleton.1 m <;> replace f := of_decide_eq_true f
  · exact ⟨⟨⟨Z, { g := 0 }, b, e, 0, (unshared T L).cards, 0, 0, 0, false⟩, rfl, rfl⟩, use F (paired.resolve_left nofun) ⟨f.1.2.2.2.2.1, f.2.1⟩ f.2.2.2.2.1.2⟩
  · exact ⟨⟨_, rfl, rfl⟩, use F f.1.bound ⟨f.1.2.1.1.2.2.2.2.1, f.1.2.1.2.2.2.1.trans_lt (by norm_num)⟩ f.2.2.2.2.1.2.2⟩
/-- **Positions are fixed in long bf16**, and in short bf16 on the same frame. At all weights that the extractor gives, in each layer: a head reads the same key head in both functions, or adds nothing in either;
the layers that the frame names see all keys without turns and under public factors; the others see their chunk, and if the frame lists rows they turn by the numbers of one. It isn't shown that weights make use of far text. -/
theorem pairedPositionsAreFixed [Intake] {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {frame blocks entries} (floats : setup.layout.lineup.framed.core = .exact frame blocks entries 0)
    (paired : setup.layout.lineup.afar ∨ frame.bound) (weights : setup.Weights) :
    (∃ far : Far.Whole, far.Z = frame ∧ weights.function.map (·.logits) = some (if setup.layout.lineup.afar then far.logits else far.near.logits)) ∧
    ∀ layer < frame.layers, let numbers := Bf16.numbers weights.tensors layer; Far.Paired frame numbers ∧ Far.Placed frame numbers layer ∧
      (frame.fixes ≠ [] → ¬frame.isFar layer → ∃ row ∈ frame.rows, row.position ≠ .none ∧ Says.Fix.Turns row.position (.inverseRoot 128) none numbers frame.turns) := by
  obtain ⟨b, m, F⟩ := weights.plain.2.2.1.1
  obtain ⟨P, k, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  rw [show weights.function = some P from k]
  exact (Proof.placed (Proof.suits read fun _ _ m => by rw [m] at floats; cases floats) floats paired (List.mem_of_getElem? k) F).imp_left (.imp fun _ => .imp_right (congrArg some))
/-- **Exact mode in rooms.** A reply that the function draws gets a class with G = 0 in each room that takes it. -/
theorem Rooms.ownReplyIsScoredExact {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (weights : rooms.Weights) (room) (member : ClientRequest) (takes : (rooms.setup room).WellFormed (0 :: member.prompt) member.output)
    (drawn : ∀ position (within : position < member.output.length), rooms.nextToken weights (member.prompt ++ member.output.take position) = some member.output[position]) :
    ∃ scoreClass ∈ staff.score weights room member, scoreClass % 7 = 0 := by
  have v c (z : c % 7 = 0) (lt : c < 42) := (validOutput_atExactClass _ (weights.at room) c z _ _).2 ⟨lt, takes.2⟩ fun i hi => (congrFun (roomsAgree rooms weights room).1 _).trans (drawn i hi)
  unfold Staff.score Staff.firstClass since; split_ifs
  · exact ⟨21, by rw [show (List.range 42).rotate 21 = 21 :: ((List.range 42).rotate 21).tail by decide, List.find?_cons_of_pos (by simpa using v 21 rfl (by omega))]; rfl, rfl⟩
  · exact ⟨0, by rw [show (List.range 42).rotate 0 = 0 :: ((List.range 42).rotate 0).tail by decide, List.find?_cons_of_pos (by simpa using v 0 rfl (by omega))]; rfl, rfl⟩
end KL.Final
