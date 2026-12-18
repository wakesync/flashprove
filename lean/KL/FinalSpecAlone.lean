-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecAlone.lean: spec, tensors and request alone fix what is proved. -/
import KL.FinalSpec
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
open Dsl (Inputs)
/-- **The spec defines what is proved.** Inputs.Holds reads the spec and its files, and neither parameters, key nor the planner's files. All weights are members. On a request for which the key has room, a listed score, a valid reply and right bits are the spec's relation on the tensors of weights and safeguard. -/
theorem theSpecsRelation [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Inputs) (tie : inputs.Ties setup.schedules setup.layout text) (weights : setup.Weights) :
    inputs.read.Commits weights.tensors ∧
    ∀ (safeguard : setup.Safeguard) prompt output bits, setup.WellFormed prompt output → prompt ≠ [] →
      (setup.schedules.allows prompt ∧ setup.ValidOutput weights prompt output ∧ setup.IsVerdict weights safeguard prompt output bits ↔ inputs.Holds weights.tensors (safeguard.tensors weights) prompt output bits) := by
  obtain ⟨x, y, z⟩ := overTheSpec setup read inputs tie weights
  refine ⟨x, fun s p o v fit some => ?_⟩
  rw [allows_iff tie p o some, Inputs.holds_iff tie, z s p o v fit]
  exact and_congr_right fun l => ⟨fun k => ⟨x, ((y p o).1 k.1).2, k.2⟩, fun k => ⟨(y p o).2 l fit k.2.1, k.2.2⟩⟩
/-- In rooms under one spec and one reading of its files, at a listed score, a reply that is valid in some room, with score and bits of another, is in the relation of the spec without its judges. -/
theorem Rooms.theSpecsRelation {kinds} (rooms : Rooms kinds) {pin : rooms.Room → _} {texts : rooms.Room → _} {text tokens : rooms.Room → String}
    (read : ∀ room, (rooms.setup room).Read (pin room) (texts room) (some (text room)) (tokens room)) (inputs : rooms.Room → Inputs)
    (tie : ∀ room, (inputs room).Ties (rooms.setup room).schedules (rooms.setup room).layout (text room)) (oneSpec : ∀ room, (inputs room).spec = (inputs 0).spec ∧ (inputs room).read = (inputs 0).read)
    (room) (weights : rooms.Weights) (safeguard : rooms.Safeguard) {prompt output bits} (listed : (rooms.setup room).schedules.allows prompt) (valid : rooms.ValidOutput weights prompt output)
    (right : (rooms.setup room).IsVerdict (weights.at room) (safeguard.at room) prompt output bits) :
    (inputs room).Holds (weights.at room).tensors ((safeguard.at room).tensors (weights.at room)) prompt output bits := by
  obtain ⟨⟨other, fit⟩, all⟩ := valid
  obtain ⟨own, e, z⟩ := Final.Proof.verdict _ (read room) (tie room) (weights.at room); obtain ⟨_, e', z'⟩ := Final.Proof.verdict _ (read other) (tie other) (weights.at other)
  obtain ⟨a, b, c⟩ := overTheSpec _ (read other) _ (tie other) (weights.at other)
  have spec := (oneSpec room).1.trans (oneSpec other).1.symm; have core : (rooms.setup room).layout.lineup.core = (rooms.setup other).layout.lineup.core := Rooms.Proof.near rooms room other
  have k (U : Lineup) : U.computing = U.core.computing := by cases U <;> rfl
  have q : (rooms.setup room).schedules.terms.toManner.computing = (rooms.setup other).schedules.terms.toManner.computing := by
    rw [(tie room).manner.1, (tie other).manner.1, Inputs.guards, Inputs.own, spec]; congr 1
    generalize (rooms.setup room).layout.lineup = U, (rooms.setup other).layout.lineup = V at core; cases U <;> cases V <;> first | rfl | cases core
  rw [k, core, ← k, q] at e
  cases e.symm.trans e'
  have laid := (rooms.alike room).layout.trans (rooms.alike other).layout.symm
  have w : (weights.at room).tensors = (weights.at other).tensors := congrArg (fun L : Layout => L.at .weight weights.1 weights.1) laid
  have g : (safeguard.at room).tensors (weights.at room) = (safeguard.at other).tensors (weights.at other) := congrArg (fun L : Layout => L.at .guard weights.1 safeguard.1) laid
  have fit' := ((b ..).1 (all other fit)).1
  have y := ((z ..).1 right).2; rw [w, g, Inputs.guards, Inputs.own, spec] at y
  refine (Inputs.holds_iff (tie room)).2 ⟨(allows_iff (tie room) prompt output (by rintro rfl; cases listed)).1 listed, ?_⟩
  rw [(oneSpec room).2.trans (oneSpec other).2.symm, w, g]
  exact ⟨a, ((b ..).1 (all other fit)).2, (c _ _ _ _ fit').1 ((z' ..).2 ⟨fun _ => fit'.2.2.more (Final.Proof.facts _).2.2.2.1.2.1, y⟩)⟩
/-- Two files with different bytes and one digest. -/
def FilesCollide (inputs inputs' : Inputs) : Prop := inputs.given = none → inputs'.given = none → ∃ a ∈ inputs.data, ∃ b ∈ inputs'.data, Dsl.FilesCollide a b
theorem Proof.filled_alike {x y : Inputs} {spec : Dsl.Spec} (a : ∀ d ∈ spec.files, (x.contents.lookup d).isSome) (b : ∀ d ∈ spec.files, (y.contents.lookup d).isSome) (apart : ¬FilesCollide x y) : spec.filled x.contents = spec.filled y.contents := by
  obtain ⟨p, k⟩ := Classical.not_imp.1 apart; obtain ⟨q, k⟩ := Classical.not_imp.1 k
  rw [Inputs.contents_eq p] at a ⊢; rw [Inputs.contents_eq q] at b ⊢; exact Dsl.Spec.filled_alike a b fun s u t v c => k ⟨s, u, t, v, c⟩
/-- **One spec, one relation**, whatever the parameters and keys, short of a collision of two files. -/
theorem oneSpecOneRelation {T T' : Papers} {L L' text text'} {inputs inputs' : Inputs} (tie : inputs.Ties T L text) (tie' : inputs'.Ties T' L' text') (oneSpec : inputs.spec = inputs'.spec) (apart : ¬FilesCollide inputs inputs') :
    inputs.read = inputs'.read ∧ inputs.Holds = inputs'.Holds := by
  have one : inputs.read = inputs'.read := by
    have u := tie.filed; have v := tie'.filed; unfold Inputs.filed Inputs.read Inputs.own Dsl.Spec.resolved at *; rw [← oneSpec] at v ⊢; rw [Proof.filled_alike u v apart]
  exact ⟨one, by funext w g p o v; simp only [Inputs.Holds, Inputs.Lists, Inputs.own, one, oneSpec]⟩
/-- **Two setups that are tied to one spec prove alike**, short of two files with one digest. With the same tensors a request for which both keys have room holds in both or in neither. -/
theorem theSpecAloneFixesTheClaims [Intake] (setup other : Setup) {pin texts text tokens pin' texts' text' tokens'} (read : setup.Read pin texts (some text) tokens) (read' : other.Read pin' texts' (some text') tokens')
    {inputs inputs' : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) (tie' : inputs'.Ties other.schedules other.layout text') (oneSpec : inputs.spec = inputs'.spec) (apart : ¬FilesCollide inputs inputs')
    (weights : setup.Weights) (weights' : other.Weights) (same : weights.tensors = weights'.tensors) :
    ∀ (safeguard : setup.Safeguard) (safeguard' : other.Safeguard), safeguard.tensors weights = safeguard'.tensors weights' → ∀ prompt output bits, setup.WellFormed prompt output ∧ other.WellFormed prompt output → prompt ≠ [] →
      (setup.schedules.allows prompt ∧ setup.ValidOutput weights prompt output ∧ setup.IsVerdict weights safeguard prompt output bits ↔
        other.schedules.allows prompt ∧ other.ValidOutput weights' prompt output ∧ other.IsVerdict weights' safeguard' prompt output bits) := by
  intro s s' e p o v fit some
  rw [(theSpecsRelation setup read inputs tie weights).2 s p o v fit.1 some, (theSpecsRelation other read' inputs' tie' weights').2 s' p o v fit.2 some, (oneSpecOneRelation tie tie' oneSpec apart).2, same, e]
end KL.Final
