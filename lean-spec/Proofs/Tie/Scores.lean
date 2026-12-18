-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalMemberGuard
import Proofs.Tie.Rules

/-! Facts on a key that is tied to inputs. -/

namespace Proofs.Tie
open KL KL.Final KL.Klv KL.Bridge KL.Ends
open KL.Dsl (Inputs)
variable [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text)

include tie in
theorem sizes : setup.schedules.terms.vocabulary = inputs.read.vocab ∧ setup.schedules.terms.start = inputs.read.start := by
  obtain ⟨⟨-, two, -⟩, each, -⟩ := of_decide_eq_true tie.seated.2
  obtain ⟨P, mem⟩ := List.exists_mem_of_length_pos (two.ge.trans_lt' one_pos)
  obtain ⟨⟨shelf, -, -, -, start, -⟩, -⟩ := of_decide_eq_true (each P mem).1
  have terms := (Proof.facts setup).2.2.2.2.2 P mem
  exact ⟨(congrArg (·.vocabulary) terms).symm.trans (congrArg (·.vocab) shelf).symm, (congrArg (·.start) terms).symm.trans start.symm⟩

include read tie in
/-- With a rule in the text, a reply within its score is valid, also at a score that isn't listed. -/
theorem valid_of_rule (weights : setup.Weights) {p o D M} (rule : IsRule inputs.read D) (fit : setup.WellFormed p o) (m : M ∈ inputs.read.opened weights.tensors)
    (met : D.IsMet (Eval.eval inputs.read M) (.ofWire (request p o))) : setup.ValidOutput weights p o := by
  obtain ⟨program, machine, _, _, reads, law, -, scored, -⟩ := Proof.gives setup read tie weights; obtain ⟨M, opened, ⟨member, same, ends⟩, unit, calm⟩ := Proof.opensMember setup read tie reads
  cases opened.symm.trans m
  obtain ⟨_, _, _, sits⟩ := tie.sits
  have vocab := (sizes setup tie).1
  have e := tie.batched.1.1
  have formed := (Eval.valid_iff (Proof.question setup)).1 fit.2.2
  have meets := Eval.scored_iff same (r := request p o) (D := D) (n := Says.rows setup.schedules setup.layout) (vocab.trans ends.1.symm) (e ▸ Nat.le_add_right ..)
  erw [e] at formed meets
  obtain ⟨B, a, _, b⟩ := (rule_iff sits (g := 0)).1 rule
  exact (scored ..).2 ⟨fit, (meets (Eval.scored_usual sits B a _ D b)).2 ⟨formed, met⟩⟩

theorem rows_eq : setup.further.isSome → Single.rows setup.schedules setup.layout = setup.schedules.terms.rows := by
  have le := (Proof.facts setup).2.2.2.1.2.1
  revert le
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, shared⟩, yes, -⟩ := setup <;> intro le k; · cases k
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨t, -⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  by_cases near : L.lineup.lengthy; · exact if_pos near
  refine le.antisymm (le_of_le_of_eq ?_ (if_neg near).symm)
  replace t := (Bool.and_eq_true_iff.1 t).2; unfold Says.Further.takes at t; split_ifs at t
  exacts [(of_decide_eq_true t).2.2.2.1.2.trans_eq (if_neg near), (of_decide_eq_true t).2.2.1.2.2.1.trans_eq (if_neg near)]

end Proofs.Tie
