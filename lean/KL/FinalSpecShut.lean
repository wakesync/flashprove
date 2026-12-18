-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecShut.lean: the length of a key in the parameters, and the requests that it takes. -/
import KL.FinalSpec
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
/-- **A tied key's length** is the number of rows that its requests may use: all of them, or those ahead of the shut row. A length under that of question and prompt counts as this. -/
theorem keyLength [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    max (inputs.key.field "length").number (inputs.guards.asked + inputs.guards.ahead) = setup.schedules.terms.upTo (Says.rows setup.schedules setup.layout) := by
  have facts := (Proof.facts setup).2.2.2.2.2
  have plain {T L text} (k : Says.suits T L text) : (Says.rule T.terms (Says.rows T L)).maximumLength + T.terms.added = T.terms.upTo (Says.rows T L) := (of_decide_eq_true k).1.2.2.2.1
  have rows : (Says.rule setup.schedules.terms (Says.rows setup.schedules setup.layout)).maximumLength + setup.schedules.terms.added = setup.schedules.terms.upTo (Says.rows setup.schedules setup.layout) := by
    have st := read.stated; split_ifs at st with stock
    · exact (of_decide_eq_true stock).2.elim (fun k => plain (of_decide_eq_true k).2.1) fun k => Proof.classRows (Bool.and_eq_true_iff.1 k).2
    · obtain ⟨⟨X, a⟩, f⟩ := Option.ne_none_iff_exists'.1 st.1
      have k := Proof.furtherTakes setup f; unfold Says.Further.takes at k; split_ifs at k
      exacts [Proof.classRows (of_decide_eq_true k).2.1, plain (of_decide_eq_true k).2.1.1]
  have m : _ ∈ pair setup.schedules setup.layout := List.getElem_mem Lineup.length_members.1
  have added : setup.schedules.terms.added = _ := (congrArg (·.added) (facts _ m)).symm.trans (tie.sized.1 _ m).1.1
  rw [tie.batched.1.1, added] at rows
  simp only [Dsl.Inputs.rule, Dsl.decodingRule, Dsl.Inputs.guards] at rows ⊢; omega
/-- **The requests for a key of this length**: words of the wire's form, tokens of the vocabulary behind the start token, and room for question and prompt. -/
def _root_.KL.Dsl.Spec.Takes (spec : Dsl.Spec) (length : ℕ) (prompt reply : List ℕ) : Prop := let r := request prompt reply
  r.scoreClass < 42 ∧ (∀ word ∈ prompt.tail, word < 2 ^ 32) ∧ 0 < r.promptLength ∧ r.promptLength < r.length ∧ r.temperature ≤ 320 ∧ (∀ x ∈ r.text, x < spec.vocab) ∧ (∀ s ∈ spec.start, r.token 0 = s) ∧
    r.length ≤ length - spec.guards.asked - spec.guards.ahead
/-- **A tied key takes just these.** -/
theorem wellFormed_iff (setup : Setup) {text} (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) (prompt reply) :
    setup.WellFormed prompt reply ↔ inputs.own.Takes (inputs.key.field "length").number prompt reply := by
  have rule := tie.batched.1.1
  refine and_congr_right' (and_congr_right' ((Eval.valid_iff (Proof.question setup)).trans ?_))
  rw [show setup.schedules.terms.vocabulary = _ from congrArg (·.vocabulary) rule, show setup.schedules.terms.start = _ from congrArg (·.startToken) rule]; erw [rule]; rfl
end KL.Final
