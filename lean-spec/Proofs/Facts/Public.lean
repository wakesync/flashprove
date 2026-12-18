-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Facts.PublicKit
import Proofs.Goals.EvalPublic

open Statements KL KL.Eval KL.Eval.Int Proofs.Facts

theorem Proved.publicNumbersAreNear : delta% Statements.Goal.publicNumbersAreNear := by
  intro s passes M member
  unfold testPublicNumbers at passes
  split at passes; swap; · cases passes
  rename_i model one
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true] at passes
  obtain ⟨x, read, dims, each⟩ := passes
  have read : model.numbers = .ok x := by revert read; cases model.numbers <;> simp [Except.toOption]
  obtain ⟨offered, -, writes, -⟩ := Dsl.Model.numbers_ok read
  obtain ⟨D, dims⟩ : ∃ D, x.dims = .ok D := by revert dims; cases x.dims <;> simp [Except.toBool]
  have width : @Ten.Dims.width D = x.ends.dModel := by
    unfold Numbers.dims Ten.Dims.make at dims; dsimp only at dims; split_ifs at dims
    exact (congrArg (@Ten.Dims.width ·) (Except.ok.inj dims)).symm.trans rfl
  rcases M with N | N | N | N <;> obtain ⟨m, mem, inst, -, bounds⟩ := member <;> rw [one, List.mem_singleton] at mem <;> subst mem
  rotate_left; iterate 3 exact absurd (writes.symm.trans inst.1.1) (by decide)
  have bounds : Transformer.KeygenBounds N := by
    have := Dsl.Model.keygen read inst; simpa only [Transformer.InBounds, this, if_true] using bounds
  obtain ⟨ends, layers⟩ := Transformer.written_of read inst bounds
  refine ⟨N, rfl, fun layer mem => ?_⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨W, own, r, e, is⟩ := layers.get lt (layers.length_eq ▸ lt)
  have my := List.get_mem x.layers ⟨i, layers.length_eq ▸ lt⟩
  generalize x.layers.get _ = y at is my; obtain ⟨A, B⟩ := y
  obtain ⟨A', W', B', own', r', e', u, -, c, d⟩ := bounds.1 i lt
  rw [List.getElem?_eq_getElem lt, show N.layers[i] = _ from is] at u; cases u
  have test := each _ my
  obtain ⟨⟨⟨att, ok⟩, silu⟩, more⟩ := test
  have rules := Numbers.rule offered my
  simp only [Attention.rules, FeedForward.rules, RMSNorm.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at rules
  have bits : A.norm.out.bits = A.norm.code.bits + 3 := by tauto
  have mine : (B.mlp.rules x.sum).Hold := by tauto
  refine ⟨A, W, B, own, r, e, is, ends ▸ faint att, fun V => ?_⟩
  have wide : N.ends.dModel = @Ten.Dims.width D := by rw [width, ← ends]
  rw [wide] at c d ⊢
  obtain ⟨code, z, bytes, inp, act⟩ := inputs bits ok V
  refine ⟨fun n lt => ⟨curves mine silu lt, by rw [bytes]; exact line_le c.2.1 lt inp⟩, fun R m => ?_⟩
  obtain ⟨g, sl⟩ := Bool.and_eq_true_iff.1 (show (testGate R.gate && Says.siluOk R.expert.ten R.expert.gateUp.maxSum) = true by rw [Option.mem_def.1 m] at more; exact more)
  have theirs : (R.expert.rules x.sum).Hold := by
    have := rules.2.2; rw [Option.mem_def.1 m] at this; exact fun q k => this q (List.mem_append_left _ k)
  refine ⟨(gate g).1, fun logit j lt n ln => ⟨curves theirs sl ln, ?_⟩⟩
  rw [code]
  refine line_le ((d R m).2.2 j lt).1 ln ?_
  have := Ten.Input.share (l := 0) (code := z) (by omega) (by simpa using inp) ((gate g).2 logit)
  simp only [act, pow_zero, one_mul, Nat.sub_zero, A.norm.code.bits_eq] at this ⊢
  simpa only [Transformer.round_pos (show 0 < R.gate.outBits + 4 by omega)] using this
