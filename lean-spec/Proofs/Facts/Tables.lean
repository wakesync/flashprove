-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalBf16MixedStored
import KL.ReadHybridCurves
import KL.SeatBits
import KL.TransformerTables
import Proofs.Facts.TablesKit
import Proofs.Goals.EvalTables

open Statements KL.Eval KL.Says Proofs.Facts

theorem Proved.integerTablesAreNear : delta% Statements.Goal.integerTablesAreNear := by
  intro passes
  have T := tested passes
  refine ⟨⟨fun s m => ⟨?_, ?_⟩, ?_⟩, ⟨fun s m => ⟨?_, ?_⟩, ?_⟩, fun P t => ?_⟩
  · rw [funext (Int.ExpTable.at_cells (T := .exp16 s) rfl)]; exact nearExp (tail_of (T.exps s m).1)
  · rw [funext (Int.ExpTable.at_cells (T := .exp18 s) rfl)]; exact nearExp (tail_of (T.exps s m).2)
  · unfold General.exp; simp only [KL.Eval.curve_eq]; exact nearExp (tail_of T.power)
  · unfold Int.SigmoidTable.at; simp only [KL.Eval.curve_eq]; exact nearSigmoid (sigmoid_of (T.shares s m _ (.head _)))
  · unfold Int.SigmoidTable.at; simp only [KL.Eval.curve_eq]; exact nearSigmoid (sigmoid_of (T.shares s m _ (.tail _ (.head _))))
  · unfold General.sigmoid; simp only [KL.Eval.curve_eq]; exact nearSigmoid (sigmoid_of T.share)
  intro k lt
  have w := (warm_of T.warm).2 k (by simpa using lt)
  have e (j) (l : j < 32) : (Array.ofFn fun k : Fin 32 => Int.LogPosition.at ⟨1, 0⟩ k).getD j 0 = Int.LogPosition.at ⟨1, 0⟩ j := by simp [Array.getD, l]
  simp only [e k lt, e 0 (by decide), show Int.LogPosition.at ⟨1, 0⟩ 0 = 2048 from rfl, _root_.round_eq] at w
  rw [show P.at t = Int.LogPosition.at ⟨1, 0⟩ k by simp only [Int.LogPosition.at, add_zero, Nat.div_one, k], w]
  exact congrArg Int.floor (by push_cast; ring)

theorem Proved.hybridTablesAreNear : delta% Statements.Goal.hybridTablesAreNear := by
  intro passes
  have T := tested passes
  obtain ⟨sig, -, silu, ⟨n, a, b, soft⟩, dbl, sq, -⟩ := Hybrid.follows T.super T.walk T.shorter
  have low := Menu.Distant.lowered (Menu.Distant.low_of T.far) T.walk
  have bent (S : KL.Super.Silu) (m : S ∈ [KL.Super.plainX, KL.Super.finerX, KL.Super.bcSilu, KL.Super.plainZ, KL.Super.finerZ]) (some : S.runs ≠ []) :
      ∀ last ∈ (Hybrid.bend S).pieces.getLast?, IsNearSilu (Hybrid.bend S).value (2 ^ (Hybrid.bend S).k * (last.start + 2 ^ (Hybrid.bend S).h) - 1) := by
    have e : S.runs.getLast? = .some (S.run (S.runs.length - 1)) := by
      have := List.length_pos_iff.2 some
      rw [List.getLast?_eq_getElem?, KL.Super.Silu.run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [funext (Hybrid.bend_eq S)]
    simp only [Hybrid.bend, List.getLast?_map, e, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
    exact nearSilu (silu S m)
  have square (k : ℕ) (f : ℤ → ℤ) (h : IsSquared f (255 * 2 ^ k)) : ∃ n v : ℝ, 64 ≤ n ∧ n ≤ 2 ^ k ∧ 0 < v ∧ ∀ x : ℤ, x ≤ 255 * 2 ^ k → |f x / v - (max x 0 / n) ^ 2| ≤ 1 / 3 + |x / n| / 16 := by
    obtain ⟨n, v, a, b, c, d⟩ := h
    exact ⟨n, v, a, by push_cast at c; linarith, b, fun x l => d x (by exact_mod_cast l)⟩
  refine ⟨⟨?_, ?_⟩, fun high C m => ?_, fun k m => ?_, ⟨n, a, b.trans (by norm_num), fun x l => ?_⟩, fun far x => ?_⟩
  · rw [funext Hybrid.falling_eq]; exact nearExp (falling_tail T.tail)
  · rw [funext Hybrid.sigmoid_val]; exact nearSigmoid sig
  · simp only [Hybrid.value_curve, Hybrid.gate_curve, Hybrid.vector_curve, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> cases high <;> exact bent _ (by simp [KL.Super.xSilu, KL.Super.zSilu]) (List.cons_ne_nil _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl; exacts [square 12 _ sq.1, square 13 _ sq.2]
  · rw [Hybrid.step_val]; exact soft x (by omega)
  cases far
  · exact ⟨fun k => by rw [Hybrid.decay_near]; exact dbl x (by omega), nofun⟩
  refine ⟨fun k => by rw [Hybrid.decay_far]; exact low.1.1 x (by omega), fun _ k => ?_⟩
  rw [Hybrid.lower_eq KL.Super.lighter rfl rfl rfl x |> (show Hybrid.exp2Weight.valueInScan true x = _ from ·)]; exact low.1.2 x (by omega)

theorem Proved.bf16TablesAreNear : delta% Statements.Goal.bf16TablesAreNear := by
  intro x
  rw [Real.sigmoid_def, ← div_eq_mul_inv, ← one_div]
  refine ⟨Bf16.sigmoid_eq ▸ sigmoid_near x, ⟨fun a b => KL.Bf16.decay_near ⟨a, b⟩, fun h => ?_⟩, ?_, Blend.square_near, fun passes => ?_⟩
  · rw [Bf16.exp2NegBin_eq]
    exact Remote.decays _ (Int.floor_lt.2 (by push_cast; linarith)) _ ⟨by exact_mod_cast Int.floor_le (256 * x), by exact_mod_cast Int.lt_floor_add_one (256 * x)⟩
  · simp only [Bf16.silu_eq]
    by_cases k : x < -25345 / 256
    · rw [if_pos k]; exact KL.Bf16.silu_zero k
    · rw [if_neg k]; exact fun a b => (KL.Bf16.silu_near ⟨not_lt.1 k, a⟩ b).1
  obtain ⟨a, b, ⟨⟨c, d⟩, e, f⟩, -⟩ := Blend.follows (tested passes).mixed
  refine ⟨Bf16.sigmoidLut_eq ▸ a x, Bf16.logSoftplus_eq ▸ b x, fun P₀ b₀ s₀ m z => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have := c z; rw [Int.cast_mul, Int.cast_one] at this; exact this
  · have := d z; rw [Int.cast_mul, Int.cast_one] at this; exact this
  · have := e z; rw [Int.cast_mul, Int.cast_neg, Int.cast_one] at this; exact this
  · have := f z; rw [Int.cast_mul, Int.cast_neg, Int.cast_one] at this; exact this
