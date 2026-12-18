-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpec.lean: the tie of a key to its spec: scores, text and digests. The relation is in KL/FinalSpecAlone. -/
import KL.FinalSpecRuns
import KL.AnyTie
import KL.CardsNarrow
import KL.FinalPlaced
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve VerifiableInference
open Dsl (Inputs)
/-- **klv keep with a spec** gives the tie: the inputs are the files as written, at one of the keys. -/
theorem tiedKey_ties (setup : Setup) {pin texts text tokens spec parameters inputs} (read : setup.Read pin texts (some text) tokens) (yes : Dsl.tiedKey pin texts text spec parameters = some inputs) :
    inputs.Ties setup.schedules setup.layout text ∧ inputs.Prepared spec parameters := by
  unfold Dsl.tiedKey at yes
  obtain no | ⟨-, T, e, k⟩ := Main.pinned_eq none (fun T laid => (Dsl.inputsOf spec parameters).find? (·.ties T (laidBy laid) text)) pin texts
  · cases no.symm.trans yes
  rw [k] at yes; obtain rfl : T = setup.schedules := (Prod.mk.inj (Except.ok.inj (e.symm.trans read.read.1))).1
  refine ⟨read.read.2 ▸ Inputs.ties_sound _ (by simpa using List.find?_some yes), ?_⟩
  have m := List.mem_of_find?_eq_some yes; unfold Dsl.inputsOf at m; split at m; swap; · cases m
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (Inputs.prepared_iff _).2 ⟨_, ‹_›, rfl, rfl, rfl⟩
/-- **A tied key takes the scores and temperatures that the spec lists**, and no others. -/
theorem allows_iff {schedules : Papers} {layout text} {inputs : Inputs} (tie : inputs.Ties schedules layout text) (prompt output) (some : prompt ≠ []) : schedules.allows prompt ↔ inputs.Lists (request prompt output) := by
  obtain ⟨-, ⟨few, bits⟩, hot⟩ := tie.scores
  have k : schedules.scores.testBit (prompt.headD 0) = inputs.own.decoding.lists (prompt.headD 0) := by
    by_cases c : prompt.headD 0 < 42; · exact bits _ c
    rw [Nat.testBit_lt_two_pow (few.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]; exact (decide_eq_false fun k => c k.1).symm
  simp only [Papers.allows, Inputs.Lists, request, k, hot]; simp [some]
/-- A request with a valid reply fits the key. -/
theorem Proof.fitsKey [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) {weights prompt output}
    (valid : setup.ValidOutput weights prompt output) : let asked := request prompt output; 0 < asked.length ∧ asked.length ≤ inputs.rule.maximumLength :=
  let ⟨_, _, _, _, _, _, _, scored, _⟩ := Proof.gives setup read tie weights; have fit := ((scored ..).1 valid).2.1
  ⟨fit.1.trans fit.2.1, fit.2.2.2.2.2⟩
/-- **One key's text is that of one model and its blocks**, and on one set of files it has one length. -/
theorem textFixesTheSpec {schedules layout schedules' layout' text} {inputs inputs' : Inputs} (tie : inputs.Ties schedules layout text) (tie' : inputs'.Ties schedules' layout' text) :
    inputs.spec = inputs'.spec ∧ (schedules = schedules' ∧ layout = layout' → inputs.rule = inputs'.rule) := by
  obtain ⟨_, _, a⟩ := Proof.key tie; obtain ⟨_, _, b⟩ := Proof.key tie'
  exact ⟨congrArg (·.1) (Except.ok.inj (a.symm.trans b)), fun ⟨x, y⟩ => tie.batched.1.1.symm.trans (x ▸ y ▸ tie'.batched.1.1)⟩
/-- **The frames name the digests of the blocks**: the weights' frame the model's, the safeguard's frame that of the constraints block without a Judge and a flag that reads it. The batch's program names the key's text. -/
theorem framesNameTheDigests {schedules layout text} {inputs : Inputs} (tie : inputs.Ties schedules layout text) : let Named (frame text) := (frame.drop (frame.length - 147)).take 83 = ", states ".toUTF8.toList ++ Bridge.hex (Dsl.digestOf text) ++ ", laid as ".toUTF8.toList
    ((∃ text, inputs.spec.modelAlone.text = .ok text ∧ Named (Says.modelFrame schedules layout) text) ∧ ∃ text, inputs.own.guardText = .ok text ∧ Named schedules.guard.frame text) ∧
    Dsl.keyText inputs.spec inputs.parameters inputs.key = .ok text ∧ schedules.states = Says.digest text.toUTF8.toList := by
  obtain ⟨a, b, c⟩ := tie.framed; obtain ⟨x, u, b⟩ := (Option.any_eq_true ..).mp b; obtain ⟨y, v, c⟩ := (Option.any_eq_true ..).mp c
  have k {f a} (h : Says.Last f (Dsl.tag ++ a)) : (f.drop (f.length - 147)).take 83 = ", states ".toUTF8.toList ++ Bridge.hex (Dsl.digestOf a) ++ ", laid as ".toUTF8.toList := by unfold Says.Last at h; rwa [Says.digest, hexDigest] at h
  exact ⟨⟨⟨x, Dsl.ok_of u, k (of_decide_eq_true b)⟩, y, Dsl.ok_of v, k (of_decide_eq_true c).1⟩, Dsl.ok_of tie.whole.1, a⟩
/-- **The weights' frame fixes the model block**, short of a collision of the two canonical texts. -/
theorem frameFixesTheModelBlock {schedules layout text schedules' layout' text'} {inputs inputs' : Inputs} (tie : inputs.Ties schedules layout text) (tie' : inputs'.Ties schedules' layout' text')
    (sameFrame : Says.modelFrame schedules layout = Says.modelFrame schedules' layout') :
    inputs.spec.modelAlone = inputs'.spec.modelAlone ∨ ∃ x y, inputs.spec.modelAlone.text = .ok x ∧ inputs'.spec.modelAlone.text = .ok y ∧ Dsl.Collide x y := by
  obtain ⟨⟨⟨x, a, u⟩, -⟩, -⟩ := framesNameTheDigests tie; obtain ⟨⟨⟨y, b, v⟩, -⟩, -⟩ := framesNameTheDigests tie'; rw [sameFrame] at u
  refine (Dsl.same_or_collide (Bridge.Tie.hex_inj (List.append_cancel_left (List.append_cancel_right (u.symm.trans v))))).imp ?_ fun k => ⟨x, y, a, b, k⟩
  rintro rfl; exact Except.ok.inj ((Dsl.Spec.read_text a).symm.trans (Dsl.Spec.read_text b))
/-- **The safeguard's frame fixes the constraints block** without a Judge and a flag that reads it, short of a collision. -/
theorem frameFixesTheSafeguardsBlock {schedules layout text schedules' layout' text'} {inputs inputs' : Inputs} (tie : inputs.Ties schedules layout text) (tie' : inputs'.Ties schedules' layout' text')
    (sameFrame : schedules.guard.frame = schedules'.guard.frame) :
    inputs.own.blocks = inputs'.own.blocks ∨ ∃ x y, inputs.own.guardText = .ok x ∧ inputs'.own.guardText = .ok y ∧ Dsl.Collide x y := by
  obtain ⟨⟨-, x, a, u⟩, -⟩ := framesNameTheDigests tie; obtain ⟨⟨-, y, b, v⟩, -⟩ := framesNameTheDigests tie'; rw [sameFrame] at u
  refine (Dsl.same_or_collide (Bridge.Tie.hex_inj (List.append_cancel_left (List.append_cancel_right (u.symm.trans v))))).imp ?_ fun k => ⟨x, y, a, b, k⟩
  rintro rfl; have p := tie.framed.2.2; have q := tie'.framed.2.2; rw [a] at p; rw [b] at q
  simp only [Except.toOption, Option.any_some, decide_eq_true_eq] at p q; exact Option.some.inj (p.2.symm.trans q.2)
end KL.Final
