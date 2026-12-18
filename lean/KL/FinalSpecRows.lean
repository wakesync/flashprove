-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecRows.lean: logits are those of the member, and the model block alone fixes the member. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.FinalSpecAlone
import KL.FinalFar
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
open Dsl (Inputs)
attribute [local irreducible] Says.Menu.held in
theorem Proof.logits [Intake] {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {w : setup.Weights} {program machine detectors secret} (h : setup.Reads text w program machine detectors secret) :
    ∃ function ∈ w.function, ∀ l v, (machine.meaning program).logit l (l.length - 1) v = function.logits w.tensors l v := by
  obtain ⟨⟨⟨_, m₀, F⟩, -⟩, -⟩ := w.plain.2.2; obtain ⟨Q, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m₀)
  refine ⟨Q, m, ?_⟩
  by_cases c : ∃ P D, setup.layout.lineup = .menu P D
  · obtain ⟨P, D, U⟩ := c
    have s : Says.Menu.suits setup.schedules setup.layout := by
      have r := read.stated; split_ifs at r with y
      · refine (of_decide_eq_true y).2.elim (fun a => ?_) fun a => (Bool.and_eq_true_iff.1 a).2
        have := (of_decide_eq_true (of_decide_eq_true a).2.1).2.2; rw [U] at this; cases this
      obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e)
      unfold Says.Further.takes at b; rw [U] at b; exact (of_decide_eq_true b).2.1
    rw [Says.Menu.suits, U] at s
    obtain rfl : Q = (@Says.Menu.whole setup.schedules setup.layout D P).player := List.mem_singleton.1 (Says.Menu.pair_eq (T := setup.schedules) U ▸ (List.mem_of_getElem? m : Q ∈ pair setup.schedules setup.layout))
    obtain ⟨_, _, ⟨_, _, V, rfl, rfl, -⟩ | ⟨_, -, _, r, -⟩, -⟩ := h
    · cases U.symm.trans V; obtain ⟨_, _, -, ⟨A, -⟩, -⟩ := Says.Menu.chosen s F; exact A.logit
    · rw [Says.programs, U] at r; simp [Says.readers, Lineup.whole] at r
  have k := Says.reads (Proof.suits read fun P D e => c ⟨P, D, e⟩)
  obtain ⟨_, _, ⟨_, _, V, -⟩ | ⟨_, -, _, r, -, u⟩, -⟩ := h; · exact absurd ⟨_, _, V⟩ c
  obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 m; obtain ⟨j, rfl⟩ := List.getElem?_eq_some_iff.1 r
  obtain ⟨_, -, ⟨-, y⟩, -⟩ := k.get i j _ F
  split at u <;> obtain ⟨a, rfl⟩ := u <;> simp only [Dsl.Machine.meaning, a] <;> exact y
/-- **The logits are the member's, bit for bit**, on each text for which the key has room. -/
theorem logitsAreTheMembers [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Inputs) (tie : inputs.Ties setup.schedules setup.layout text) (weights : setup.Weights) :
    ∃ model ∈ inputs.read.opened weights.tensors, Eval.IsMember inputs.read model ∧ ∃ function ∈ weights.function,
      ∀ l : List ℕ, 0 < l.length → l.length ≤ inputs.rows → ∀ v < inputs.read.vocab, function.logits weights.tensors l v = (Eval.eval inputs.read model).logits l v := by
  obtain ⟨_, _, _, _, reads, -⟩ := Proof.gives setup read tie weights
  obtain ⟨M, m, opens, -⟩ := Proof.opensMember setup read tie reads; obtain ⟨P, p, k⟩ := Proof.logits read reads
  exact ⟨M, m, opens.member, P, p, fun l a b v c => by have := (k l v).symm.trans (opens.same.logit l a b v (opens.ends.1 ▸ c)); exact_mod_cast this⟩
/-- **One model block, one member.** Under two specs with one model block and variant, whatever their constraints, tensors hold one model, with one membership and one run, short of two files with one digest. -/
theorem oneModelOneMember {T T' : Papers} {L L' text text'} {inputs inputs' : Inputs} (tie : inputs.Ties T L text) (tie' : inputs'.Ties T' L' text')
    (oneModel : inputs.spec.modelAlone = inputs'.spec.modelAlone ∧ inputs.spec.proves = inputs'.spec.proves) (apart : ¬FilesCollide inputs inputs') :
    inputs.read.opened = inputs'.read.opened ∧ Eval.IsMember inputs.read = Eval.IsMember inputs'.read ∧ Eval.eval inputs.read = Eval.eval inputs'.read := by
  have alone (x : Inputs) : x.read.modelAlone = Dsl.Spec.resolved { x.spec.modelAlone with proves := x.spec.proves } x.contents := rfl
  have sub (x : Inputs) {d} (m : d ∈ Dsl.Spec.files { x.spec.modelAlone with proves := x.spec.proves }) : d ∈ x.own.files :=
    List.mem_eraseDups.2 (List.mem_append_left _ (by simpa [Dsl.Spec.files, Dsl.Spec.modelAlone, Inputs.own, Dsl.Spec.inner] using m))
  have one : inputs.read.modelAlone = inputs'.read.modelAlone := by
    have v {d} := @sub inputs' d; rw [alone, alone]; rw [← oneModel.1, ← oneModel.2] at v ⊢; unfold Dsl.Spec.resolved; rw [Proof.filled_alike (fun d m => tie.filed d (sub _ m)) (fun d m => tie'.filed d (v m)) apart]
  have k (s : Dsl.Spec) : Eval.IsMember s = Eval.IsMember s.modelAlone ∧ Eval.eval s = Eval.eval s.modelAlone := ⟨funext fun M => by cases M <;> rfl, funext fun M => by cases M <;> rfl⟩
  exact ⟨Dsl.Spec.opened_congr one, by rw [(k _).1, one, ← (k _).1], by rw [(k _).2, one, ← (k _).2]⟩
/-- **The same in a set**, whose rooms read one spec: one member with one run gives the logits of all rooms, and the blocks are one list of members. -/
theorem Rooms.rowsOverTheSpec {kinds} (rooms : Rooms kinds) {pin : rooms.Room → _} {texts : rooms.Room → _} {text tokens : rooms.Room → String}
    (read : ∀ room, (rooms.setup room).Read (pin room) (texts room) (some (text room)) (tokens room)) (inputs : rooms.Room → Inputs)
    (tie : ∀ room, (inputs room).Ties (rooms.setup room).schedules (rooms.setup room).layout (text room)) (oneSpec : ∀ room, (inputs room).read = (inputs 0).read) (weights : rooms.Weights) : let spec := (inputs 0).read
    (∃ model, Eval.IsMember spec model ∧ ∀ room, model ∈ spec.opened (weights.at room).tensors ∧ ∃ function ∈ (weights.at room).function,
      ∀ l : List ℕ, 0 < l.length → l.length ≤ (inputs room).rows → ∀ v < spec.vocab, function.logits (weights.at room).tensors l v = (Eval.eval spec model).logits l v) ∧
    ∀ safeguard : rooms.Safeguard, ∃ blocks, List.Forall₂ (Eval.ConstraintSet.IsMember spec) blocks spec.blocks ∧ ∀ room, spec.blocksIn ((safeguard.at room).tensors (weights.at room)) = blocks := by
  have laid room := (rooms.alike room).layout.trans (rooms.alike 0).layout.symm
  refine ⟨?_, fun s => ⟨_, blocksAreMembers _ (read 0) _ (tie 0) (weights.at 0) (s.at 0), fun room => congrArg _ (congrArg (fun L : Layout => L.at .guard weights.1 s.1) (laid room))⟩⟩
  obtain ⟨M, m, member, -⟩ := logitsAreTheMembers _ (read 0) _ (tie 0) (weights.at 0)
  refine ⟨M, member, fun room => ?_⟩
  obtain ⟨_, n, -, k⟩ := logitsAreTheMembers _ (read room) _ (tie room) (weights.at room); rw [oneSpec room] at n k
  have w : (weights.at room).tensors = (weights.at 0).tensors := congrArg (fun L : Layout => L.at .weight weights.1 weights.1) (laid room)
  cases (w ▸ n :).symm.trans m; exact ⟨n, k⟩
theorem Proof.listed' {T L text} {x : Inputs} (tie : x.Ties T L text) : T.scores.testBit (if x.own.decoding.score.isSome then 0 else 20) := by
  obtain ⟨-, ⟨-, bits⟩, -⟩ := tie.scores
  cases e : x.own.decoding.score
  · exact (bits 20 (by decide)).trans (decide_eq_true ⟨by decide, by simp [Dsl.Decoding.levels, e, Dsl.levelAt, Dsl.sumGrid], by simp [Dsl.Decoding.levels, e, Dsl.levelAt, Dsl.outlierGrid], by omega⟩)
  obtain ⟨⟨⟩, u⟩ := Option.isSome_iff_exists.1 tie.walked.1; obtain ⟨_, -, -, -, -, offered⟩ := Dsl.Spec.derives_ok (Dsl.ok_of u)
  have k := Dsl.Spec.offered_ok offered (_, "Scored", "levels are starts of [0, 4, 8, 16, 32, 64, any] and [0, 1, any]") (by unfold Dsl.Spec.offers; refine List.mem_append_right _ ?_; repeat first | exact .head _ | refine .tail _ ?_)
  have some : (x.read.ofKind ["Scored"]).map (·.2) ≠ [] := fun z => by have := tie.seated.1.1 ▸ e; simp [Dsl.Spec.decoding, List.map_eq_nil_iff.1 z] at this
  replace k := List.all_eq_true.1 (of_decide_eq_true k some); rw [tie.seated.1.1] at k
  have zero {l : List Dsl.Value} {r} (h : l ≠ [] ∧ l.isPrefixOf (.int 0 :: r)) : .int 0 ∈ l := by
    cases l; · exact absurd rfl h.1
    have := h.2; simp only [List.isPrefixOf_iff_prefix, List.cons_prefix_cons] at this; exact this.1 ▸ .head _
  exact (bits 0 (by decide)).trans (decide_eq_true ⟨by decide, zero (of_decide_eq_true (k _ (.head _))), zero (of_decide_eq_true (k _ (.tail _ (.head _)))), by simp⟩)
end KL.Final
