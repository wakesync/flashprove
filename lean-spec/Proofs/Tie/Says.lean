-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Tie.Base
import Proofs.Tie.Decoded
import Proofs.Tie.Scores

/-! The claims of a spec are those of the IOP of a description that passes for it. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Tie
open Statements Proofs.Front

theorem listed (s : Statements.Spec) (read r) (k : (s.record read).Permits r) : r.score ∈ (s.record read).scores :=
  List.mem_filter.2 ⟨List.mem_range.2 k.1, decide_eq_true ⟨k.1, fun D a => ⟨(k.2.1 D a).1, (k.2.1 D a).2.1, Nat.zero_le _⟩, fun a => ⟨(k.2.2 a).1, rfl⟩⟩⟩
theorem cold (s : Statements.Spec) (read r) (k : r.score ∈ (s.record read).scores) (z : (request (r.score :: r.prompt) r.output).temperature = 0) : (s.record read).Permits r :=
  have k := of_decide_eq_true (List.mem_filter.1 k).2
  ⟨k.1, fun D a => ⟨(k.2.1 D a).1, (k.2.1 D a).2.1, z.trans_le (Nat.zero_le _)⟩, fun a => ⟨(k.2.2 a).1, z⟩⟩
theorem small (s : Statements.Spec) (read c) (k : c ∈ (s.record read).scores) : c < 42 := List.mem_range.1 (List.mem_filter.1 k).1

theorem formed_iff (s : Statements.Spec) (read) (r : ProofRequest) (n) : (s.record read).WellFormed r n ↔
    (∀ x ∈ r.prompt, x < 2 ^ 32) ∧ (request (r.score :: r.prompt) r.output).Fits s.resolvedText.vocab n s.resolvedText.start := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [ProofRequest.decoded, request, KL.Eval.Request.text, List.length_cons, List.drop_succ_cons]
  have n : r.prompt.length + 1 - 10 = (r.prompt.drop 9).length := by rw [List.length_drop]; omega
  rw [n]; generalize r.prompt.drop 9 = x
  obtain _ | ⟨a, x⟩ := x; · simp
  simp only [List.length_append, List.cons_append, List.head?_cons, ← List.length_pos_iff, List.length_cons]
  exact ⟨fun ⟨_, b, c, d, e⟩ => ⟨by omega, by omega, e, c, d⟩, fun ⟨_, b, e, c, d⟩ => ⟨by omega, by omega, c, d, e⟩⟩

variable [KL.Final.Intake] {s par files V} (passes : checkVerifierDescription s par files) (is : Is files V)
include passes is

theorem tokens : s.resolvedText.vocab = V.model.tokens ∧ s.resolvedText.start = V.model.firstToken := by
  obtain ⟨x, _, _, _, e, -, tie⟩ := tie_at passes is 0
  have := sizes _ tie
  exact ⟨e ▸ (this.1.symm.trans (V.full_outputsAgree.tokens 0).symm), e ▸ (this.2.symm.trans (V.full_outputsAgree.firstToken 0).symm)⟩

theorem opened (w) : s.resolvedText.opened (weightsOf V w) = some (tensorReaders.model s.resolvedText (weightsOf V w)) ∧ (s.record tensorReaders).IsModel (weightsOf V w) := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  obtain ⟨M, a, b⟩ := (KL.Final.overTheSpec _ read x tie ((weightsIn V w).at 0)).1
  rw [weights_eq, e] at a; rw [e] at b
  have : tensorReaders.model s.resolvedText (weightsOf V w) = M := congrArg (Option.getD · _) a
  exact ⟨this ▸ a, show KL.Eval.IsMember _ _ from this ▸ b⟩

theorem constraints (g) : (s.record tensorReaders).AreConstraints (safeguardOf V g) := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is 0
  have := KL.Final.safeguardsHoldMembers _ read tie ((V.safeguardEquiv g).at 0)
  rw [safeguard_eq, e] at this
  simp only [Statements.Spec.record, not_judging passes, Option.map_none]
  exact this

theorem lists (p) (r : ProofRequest) : V.iop.Allows p (r.score :: r.prompt) ↔ (s.record tensorReaders).Permits r := by
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is p.1
  obtain ⟨_, _, _, sits⟩ := tie.sits
  refine (V.allows_iff p _).trans ((KL.Final.allows_iff tie _ r.output (List.cons_ne_nil _ _)).trans ?_)
  rw [KL.Dsl.Inputs.Lists, ← tie.seated.1.1, ← permits_iff sits (KL.Eval.eval x.read (tensorReaders.model x.read 0)), ← decoded_eq, e]
  rfl

theorem rescore {p o c} (few : c < 42) (k : V.iop.WellFormed (0 :: p) o) : ∃ i, (V.rooms.setup i).WellFormed (c :: p) o :=
  (V.full_outputsAgree.wellFormed _ _).1 ⟨few, k.2⟩

theorem valid_of_score (w) (r : ProofRequest) (f : V.iop.WellFormed (0 :: r.prompt) r.output) (k : (s.record tensorReaders).HasScore (weightsOf V w) r) :
    V.iop.ValidOutput w (r.score :: r.prompt) r.output := by
  obtain ⟨i, fit⟩ := rescore passes is k.1 f
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is i
  refine ((V.full_outputsAgree.validOutput_room (v := weightsIn V w) rfl i _ _).1 ?_).2
  have m := (opened passes is w).1
  by_cases some : ∃ D, IsRule s.resolvedText D
  · obtain ⟨D, rule⟩ := some
    refine valid_of_rule _ read tie _ (e ▸ rule) fit (M := tensorReaders.model s.resolvedText (weightsOf V w)) (by rw [weights_eq, e]; exact m) ?_
    rw [← decoded_eq, e]; exact k.2.2.1 D rule
  · have c : r.score = 20 := k.2.2.2 some
    refine (V.full_outputsAgree.validOutput_room (v := weightsIn V w) rfl i _ _).2 ⟨fit, ?_⟩
    rw [c]; exact ⟨⟨(by decide : 20 < 42), f.2⟩, Prover.meets_twenty _ rfl _⟩

theorem score_of_valid (w) (r : ProofRequest) (a : (s.record tensorReaders).Permits r) (k : V.iop.ValidOutput w (r.score :: r.prompt) r.output) :
    (s.record tensorReaders).HasScore (weightsOf V w) r := by
  obtain ⟨i, fit⟩ := (V.full_outputsAgree.wellFormed _ _).1 k.1
  obtain ⟨x, _, _, _, e, read, tie⟩ := tie_at passes is i
  obtain ⟨_, _, _, sits⟩ := tie.sits
  obtain ⟨-, M, m, b, c⟩ := ((KL.Final.overTheSpec _ read x tie ((weightsIn V w).at i)).2.1 _ _).1 ((V.full_outputsAgree.validOutput_room rfl i _ _).2 ⟨fit, k⟩)
  rw [weights_eq, e, Option.mem_def, (opened passes is w).1] at m
  cases m
  rw [← decoded_eq, e] at b c; rw [e] at sits
  exact ⟨a.1, b, fun D rule => let ⟨B, u, n, v⟩ := (rule_iff sits (g := 0)).1 rule; c B u n D v, fun no => (a.2.2 no).1⟩

theorem bits (p w g) (r : ProofRequest) (few : r.score < 42) (f : V.iop.WellFormed (0 :: r.prompt) r.output) :
    V.iop.bits p w g (r.score :: r.prompt) r.output = (s.record tensorReaders).bits (weightsOf V w) (safeguardOf V g) r := by
  obtain ⟨j, fit⟩ := rescore passes is few f
  let Takes i := (KL.Ends.request (r.score :: r.prompt) r.output).Valid (V.contents i).schedules.terms
  have tj : Takes j := fit.2.2.more (KL.Final.Proof.facts (V.rooms.setup j)).2.2.2.1.2.1
  obtain ⟨i, ti, e⟩ : ∃ i, Takes i ∧ (if Takes p.1 then p.1 else Classical.epsilon Takes) = i := ⟨_, by split; exacts [‹_›, Classical.epsilon_spec ⟨j, tj⟩], rfl⟩
  let q : V.iop.BatchLayout := ⟨i, (V.placeEquiv i).symm (KL.Final.Proof.facts (V.rooms.setup i)).2.1.some⟩
  let at' i := withSecrets (V.variant i).toPublicFiles (arrayOf w.1) (arrayOf g.1) fun w g => Classical.epsilon ((V.variant i).IsVerdict w g (r.score :: r.prompt) r.output)
  have same : V.iop.bits p w g (r.score :: r.prompt) r.output = V.iop.bits q w g (r.score :: r.prompt) r.output := (congrArg at' e).trans (congrArg at' (if_pos ti).symm)
  rw [same]
  obtain ⟨x, _, _, _, ex, read, tie⟩ := tie_at passes is j
  obtain ⟨_, _, _, _, -, -, tie'⟩ := tie_at passes is i
  refine ((V.full_verdictsAgree.isVerdict q w g ((weightsIn V w).at i) ((V.safeguardEquiv g).at i) rfl rfl _ _ ti _).1 ?_).symm
  refine (KL.Final.Rooms.Proof.agree j i (weightsIn V w)).2.2 (congrArg (·.marked) tie'.manner.1) _ _ _ _ (fun k => ⟨fit.1, fit.2.1, ?_⟩) ?_
  · rw [rows_eq (V.rooms.setup i) k]; exact ti
  refine ((KL.Final.overTheSpec _ read x tie ((weightsIn V w).at j)).2.2 _ _ _ _ fit).2 ?_
  have c := KL.Final.safeguardsHoldMembers _ read tie ((V.safeguardEquiv g).at j)
  rw [KL.Final.tensors_alone _ tie, weights_eq]
  rw [safeguard_eq, ex] at c ⊢
  exact ⟨_, (opened passes is w).1, c, decoded_eq r ▸ bits_eq ..⟩

end Proofs.Tie
