-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The moves of a program's papers stand step by step. -/
import Direct.FinishRenders
import Direct.Papers
namespace Readable
open KL List
theorem movesFrom_as (h : Hidden) {n rows} : ∀ {l ts made}, Opens n rows l ts made → draws l = ts.length →
    Forall₂ Step.As (l.flatMap (opened n rows)) (movesFrom h (l.flatMap (opened n rows)) ts) ∧
      (movesFrom h (l.flatMap (opened n rows)) ts).filterMap madeOf = ts.map (·.made.toList)
  | [], [], _, _, _ => ⟨.nil, rfl⟩
  | .draw :: l, _ :: ts, _, o, e => (movesFrom_as h (l := l) (ts := ts) o (by simpa [draws, Step.isDraw] using e)).imp (.cons rfl) (congrArg (_ :: ·))
  | .send .. :: _, ts, _, o, e | .commit .. :: _, ts, _, o, e | .define .. :: _, ts, _, o, e => by
    simp only [Opens] at o; cases ts <;> exact (movesFrom_as h o e).imp_left (.cons rfl)
  | .query id f .. :: _, ts, _, o, e => by
    simp only [Opens] at o
    obtain rfl | ne := eq_or_ne f indexWord
    · cases ts <;> exact (movesFrom_as h o.2 e).imp_left (.cons rfl <| .cons rfl ·)
    · rw [flatMap_cons, opened_other ne]; cases ts <;> exact (movesFrom_as h o.2 e).imp_left (.cons rfl)
  | .ghost id g :: _, ts, _, o, e => by
    simp only [Opens] at o
    cases g
    case such c =>
      cases c <;> cases ts <;> refine (movesFrom_as h o e).imp_left (.cons ?_) <;> first | exact .inl rfl | exact .inr ⟨nofun, _, rfl, nofun⟩
    all_goals cases ts <;> exact (movesFrom_as h o e).imp_left (.cons (.inl rfl))
theorem Program.moves_as {P : Program} {B} (y : P.Tidy B) (opens : P.Opens) (h : Hidden) : MovesOf P.lines P.tosses (P.moves h) := by
  have := movesFrom_as h opens.lines.2 (by
    rw [← y.tossed.1, whole, draws, countP_append, countP_eq_zero.2, zero_add]; · rfl
    have := opens.1; revert this; rcases P.index with _ | q; · exact fun _ => nofun
    exact fun k => forall_mem_append.2 ⟨fun x u => by have := k _ rfl x u; cases x <;> cases this; nofun, by simp [word, answers, Step.isDraw]⟩)
  rw [← opens.lines.1] at this
  exact ⟨_, _, rfl, this.1, forall_mem_map.2 fun _ _ => ⟨_, rfl, nofun⟩, this.2⟩
end Readable
