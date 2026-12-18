-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Facts.PublicKit
import Proofs.Facts.Tables
import Proofs.Goals.EvalMembers

open Statements KL KL.Eval KL.Eval.Int KL.Says Proofs.Facts

theorem Proved.membersLoseLittle : delta% Statements.Goal.membersLoseLittle := by
  intro passes s
  have T := tested passes
  obtain ⟨⟨exps, general⟩, ⟨sigmoids, -⟩, -⟩ := Proved.integerTablesAreNear passes
  refine ⟨fun N member commit layer m => ?_, fun N member layer m A a big h lt => ?_, by decide +kernel⟩
  · obtain ⟨_, -, -, -, bounds⟩ := member
    have bounds : Transformer.CommitBounds N := by simpa only [Transformer.InBounds, commit, Bool.false_eq_true, if_false] using bounds
    obtain ⟨-, chunked, S, -, -, each⟩ := bounds
    obtain ⟨A, W, B, mlp, router, experts, H, is, ⟨fixed, -, agrees⟩, inb, fits, -⟩ := each layer m
    have e := congrArg (·.softmax) fixed
    dsimp only at e
    have curve : A.softmax.curve = .exp16 17 := by rw [e]
    have near := (exps 17 (by decide)).1
    refine ⟨A, W, B, mlp, router, experts, is, ⟨curve ▸ near, fun R r => ?_⟩, ?_⟩
    · rw [(fits.2.2 R r).1.1]; exact (sigmoids 32 (by decide)).2
    have same : A.softmax.blockwise.isSome = chunked := by rw [e]; cases chunked <;> rfl
    rw [same]
    refine ⟨fun big h lt => ?_, fun scale => faint ?_⟩
    · have k := (inb.2.2.2 h lt).1.2.2.2.1
      have p : 0 < A.softmax.curve.at 0 := curve ▸ near.1
      refine le_trans (mul_le_mul_of_nonneg_right ?_ p.le) k
      exact_mod_cast big
    simp only [testAttention, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨⟨⟨by rw [curve]; rfl, by rw [curve]; exact (T.exps 17 (by decide)).1⟩, scale⟩, ?_⟩
    rw [e]
    cases chunked
    · simp
    · have j : Joined.joinOk ((ExpTable.exp16 17).soft 0) ⟨22, 5, (List.range 23).map fun e => 2 ^ (22 - e)⟩ = true := T.chunks
      simp only [if_true, Option.elim, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨by decide, .inr ⟨⟨by decide, .inl (by decide)⟩, j⟩⟩
  · obtain ⟨_, -, -, -, _, _, _, _, _, _, -, -, each⟩ := member
    obtain ⟨A', M, is, -, _, _, -, inb, -⟩ := each layer m
    rw [is] at a
    obtain rfl : A = A' := by rcases List.mem_cons.1 a with e | e; exacts [General.Block.attention.inj e, nomatch List.mem_singleton.1 e]
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, heads, -⟩ := inb
    refine le_trans (mul_le_mul_of_nonneg_right ?_ general.1.le) (heads h lt).2.2.2.2.2.1
    exact_mod_cast big
