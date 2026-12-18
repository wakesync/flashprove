-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DecodingRules
import KL.FinalSpecRows
import Proofs.Tie.Says
import Proofs.Tie.Wire

/-! The protocol's next token is the one that the member samples. -/

noncomputable section
namespace Proofs.Tie
open Statements Proofs.Front KL

theorem first_congr {f g : ℕ → ℤ} : ∀ {n}, (∀ u ≤ n, f u = g u) → Eval.firstMaximum f n = Eval.firstMaximum g n ∧ Eval.firstMaximum g n ≤ n
  | 0, _ => ⟨rfl, le_rfl⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := first_congr (n := n) fun u k => h u (k.trans n.le_succ)
    simp only [Eval.firstMaximum, a, h _ (b.trans n.le_succ), h _ le_rfl, true_and]
    split; exacts [le_rfl, b.trans n.le_succ]

theorem drawn {n L} {R : Eval.Run} {x y : List ℕ} (long : 9 < x.length) (v : R.vocab = n) (pos : 0 < n) (same : ∀ u < n, L (x.drop 9 ++ y) u = R.logits (x.drop 9 ++ y) u) :
    drawnToken n L (x ++ y) = sampledToken R (Nat.ofDigits (2 ^ 32) (x.take 8)) (x.getD 8 0) (x.drop 9 ++ y) := by
  have a : (request (0 :: (x ++ y)) []).text = x.drop 9 ++ y := by simp only [request, List.drop_succ_cons, List.append_nil, List.drop_append_of_le_length long.le]
  have b : (request (0 :: (x ++ y)) []).seed = Nat.ofDigits (2 ^ 32) (x.take 8) := by simp only [request, List.tail_cons, List.take_append_of_le_length (show 8 ≤ x.length by omega)]
  have c : (request (0 :: (x ++ y)) []).temperature = x.getD 8 0 := by simp only [request, List.getD_cons_succ, List.getD_append _ _ _ _ (show 8 < x.length by omega)]
  rw [drawnToken, a, b, c, firstMaximum_eq_old, sampledToken, v]
  generalize Nat.ofDigits (2 ^ 32) (x.take 8) = σ
  refine (Eval.first_wire _ _).symm.trans (first_congr fun u le => ?_).1
  rw [Check.noise_eq Proofs.Hash.sameBlake, Eval.noise_eq, same u (by omega)]

theorem next_token [KL.Final.Intake] {s par files V} (passes : checkVerifierDescription s par files) (is : Is files V) (w c x y) (f : V.iop.WellFormed (0 :: x) y) {j} (lt : j < y.length) :
    let r : Eval.Request := ProofRequest.decoded ⟨x, y, c, 0⟩
    V.iop.nextToken w (x ++ y.take j) = some (sampledToken ((s.onTensors tensorReaders).run (weightsOf V w)) r.seed r.temperature (r.prompt ++ r.reply.take j)) := by
  intro r
  obtain ⟨i, fit⟩ := rescore passes is (by decide : 20 < 42) f
  obtain ⟨X, _, _, _, e, read, tie⟩ := tie_at passes is i
  have valid := (V.full_outputsAgree.validOutput_room (w := w) (v := weightsIn V w) rfl i _ _).2 ⟨fit, ⟨(by decide : 20 < 42), f.2⟩, Prover.meets_twenty _ rfl _⟩
  have short := (Final.Proof.fitsKey _ read tie valid).2
  obtain ⟨M, m, -, P, p, same⟩ := Final.logitsAreTheMembers _ read X tie ((weightsIn V w).at i)
  obtain ⟨Q, plays⟩ := V.full_outputsAgree.plays i
  cases (plays.function _).symm.trans p
  rw [weights_eq, e, Option.mem_def, (opened passes is w).1] at m
  cases m
  rw [e] at same
  have long : 9 < x.length := by have : 0 < (0 :: x).length - 10 := f.2.2.2.1; simp only [List.length_cons] at this; omega
  have known : ∀ u ∈ x.drop 9 ++ y.take j, u < V.model.tokens := fun u k => f.2.2.2.2.2.2.1 u ((List.mem_append.1 k).elim (List.mem_append_left _) fun k => List.mem_append_right _ (List.mem_of_mem_take k))
  have pos : 0 < V.model.tokens := by
    obtain ⟨u, k⟩ := List.exists_mem_of_length_pos (l := x.drop 9) (by rw [List.length_drop]; omega)
    exact (Nat.zero_le _).trans_lt (known u (List.mem_append_left _ k))
  have vocab := (tokens passes is).1
  have logits u (k : u < V.model.tokens) : V.model.logits (weightsOf V w) (x.drop 9 ++ y.take j) u = (Eval.eval s.resolvedText (tensorReaders.model s.resolvedText (weightsOf V w))).logits (x.drop 9 ++ y.take j) u := by
    have a := congrFun (plays.logits ((weightsIn V w).at i) _ known) u
    have b := same (x.drop 9 ++ y.take j) (by rw [List.length_append, List.length_drop]; omega) (le_trans (show _ ≤ (x.drop 9 ++ y).length by simp only [List.length_append, List.length_take]; omega) (short.trans (Nat.le_add_right ..))) u (vocab ▸ k)
    rw [weights_eq] at a b; exact a.trans b
  exact congrArg some (drawn long ((run_vocab passes is w).trans vocab) pos logits)

end Proofs.Tie
