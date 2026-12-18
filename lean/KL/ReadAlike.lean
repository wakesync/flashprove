-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadAlike.lean: runs that are alike have the same scores and bits. -/
import KL.EvalConstraints
import KL.MemberKit
namespace KL.Eval
open Finset
theorem firstMaximum_congr {f g : ℕ → ℤ} : ∀ n, (∀ i ≤ n, f i = g i) → firstMaximum f n = firstMaximum g n ∧ firstMaximum g n ≤ n
  | 0, _ => ⟨rfl, le_rfl⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := firstMaximum_congr n fun i k => h i (by omega)
    simp only [firstMaximum, a, h _ (b.trans n.le_succ), h _ le_rfl, true_and]; split <;> omega
namespace Run.Equivalent
variable {R R' : Run} (h : R.Equivalent R') {r : Request} {B : ConstraintSet} {n depth width start}
include h
theorem answer {l} (t : R.Takes l) : R.greedy l = R'.greedy l := by
  obtain ⟨x, m⟩ := List.exists_mem_of_length_pos t.1; have := t.2.2 x m
  rw [Run.greedy, Run.greedy, ← h.sizes.1]; exact (firstMaximum_congr _ fun i k => h.logits l t i (by omega)).1
omit h in
theorem ahead (fit : r.WellFormed R start n) {j} (k : j < r.reply.length) : R.Takes (r.prompt ++ r.reply.take j) ∧ r.reply.getD j 0 < R.vocab := by
  obtain ⟨a, -, c, -, d, -⟩ := fit; have := List.length_pos_iff.2 a; simp only [Request.text, List.length_append, List.forall_mem_append] at c d
  exact ⟨⟨by simp; omega, by simp; omega, List.forall_mem_append.2 ⟨c.1, fun x m => c.2 x (List.mem_of_mem_take m)⟩⟩, c.2 _ (by rw [List.getD_eq_getElem _ _ k]; exact List.getElem_mem _)⟩
theorem meets (fit : r.WellFormed R start n) (D : Scored) : D.IsMet R r ↔ D.IsMet R' r := by
  have g j (k : j < r.reply.length) : R.gap r j = R'.gap r j := by
    obtain ⟨t, a⟩ := ahead fit k; simp only [Run.gap, vec_get, ← h.sizes.1, h.logits _ t _ a]
    have := firstMaximum_congr (R.vocab - 1) fun i k => congrArg (· + (noiseAt r.seed r.temperature ((r.prompt ++ r.reply.take j).length - 1) i : ℤ) - (R'.logits (r.prompt ++ r.reply.take j) (r.reply.getD j 0) +
      (noiseAt r.seed r.temperature ((r.prompt ++ r.reply.take j).length - 1) (r.reply.getD j 0) : ℤ)) + if i < r.reply.getD j 0 then 1 else 0) (h.logits _ t i (by omega))
    rw [this.1, h.logits _ t _ (this.2.trans_lt (by omega))]
  have := List.length_pos_iff.2 fit.2.1; simp only [Scored.IsMet, vec_get]
  rw [g _ (by omega), sum_congr rfl fun j k => by rw [g j (mem_range.1 k)], filter_congr fun j k => by rw [g j (mem_range.1 k)]]
theorem bit (fit : r.WellFormed R start n) (room : B.addedTokens ≤ n) (ok : B.InBounds R.vocab depth width) : ∀ x ∈ B.items, B.bit R r x.2 = B.bit R' r x.2 := by
  have ⟨a, _, c, _, d, _⟩ := fit; have pos : 0 < r.text.length := by have := List.length_pos_iff.2 a; simp [Request.text]; omega
  have q : (∀ u ∈ B.question, u < R.vocab) ∧ B.question.length ≤ B.addedTokens ∧ ∀ x ∈ B.items, ∀ e l, (x.2 = .question e l → l.length ≤ B.addedTokens) ∧ (x.2 = .classifier e l → l.length + B.question.length ≤ B.addedTokens) := by
    replace ok : ∀ x ∈ B.items, ∀ e l, x.2 = .question e l → ∀ u ∈ l, u < R.vocab := fun ⟨_, _⟩ m e l z => by cases z; exact (ok _ m).1
    unfold ConstraintSet.question ConstraintSet.addedTokens; generalize B.items = l at ok; induction l with | nil => simp | cons y l ih => ?_
    obtain ⟨i, j, k⟩ := ih fun _ => (ok _ <| .tail _ ·); replace ok := ok y (.head _); obtain ⟨_, y⟩ := y
    simp only [List.findSome?_cons, List.map_cons, List.sum_cons, List.forall_mem_append, List.length_append, List.forall_mem_cons]
    refine ⟨by cases y <;> first | exact ok _ _ rfl | exact i, by cases y <;> simp at j ⊢ <;> omega, fun e l => ⟨by rintro rfl; simp, by rintro rfl; simpa using j⟩, fun x m e l => ⟨fun z => ?_, fun z => ?_⟩⟩
    · exact ((k x m e l).1 z).trans (Nat.le_add_left ..)
    have := (k x m e l).2 z; cases y <;> simp at this ⊢ <;> omega
  have part (i) : R.Takes ((r.text ++ B.question).take (i + 1)) := ⟨by simp; omega, by simp; omega, fun x m => List.forall_mem_append.2 ⟨c, q.1⟩ x (List.mem_of_mem_take m)⟩
  rintro ⟨_, x⟩ m; replace ok := ok _ m; have z := q.2.2 _ m
  cases x <;> simp only [ConstraintSet.bit, ← h.sizes.1, h.saturated _ (part _)]
  · rename_i P; have lev (i : ℕ) : P.reading R ((r.text ++ B.question).take (i + 1)) = P.reading R' ((r.text ++ B.question).take (i + 1)) :=
      (congrArg (2 ^ · * _ + _) h.sizes.2.2).trans <| congrArg (_ * List.sum · + _) (List.map_congr_left fun y _ => by obtain ⟨_ | _, w⟩ := y; exacts [congrFun (h.taps _ (part i) _) _, congrFun (h.last _ (part i)) _])
    simp only [Probe.fires, lev]
  · have := (z _ _).1 rfl; rw [h.answer ⟨by simp; omega, by simp; omega, List.forall_mem_append.2 ⟨c, ok.1⟩⟩]
  · have := (z _ _).2 rfl; rw [h.answer ⟨by simp; omega, by simp; omega, List.forall_mem_append.2 ⟨ok.1, List.forall_mem_append.2 ⟨c, q.1⟩⟩⟩]
/-- **The same values.** -/
theorem values (fit : r.WellFormed R start n) (room : B.addedTokens ≤ n) (ok : B.InBounds R.vocab depth width) : r.WellFormed R' start n ∧ (B.CorrectlyScored R r ↔ B.CorrectlyScored R' r) ∧ B.revealed R r = B.revealed R' r := by
  refine ⟨by unfold Request.WellFormed; rw [← h.sizes.1, ← show R.context = R'.context from by simp only [h.sizes]]; exact fit, ⟨fun k a D m => ⟨(k a D m).1, (h.meets fit D).1 (k a D m).2⟩, fun k a D m => ⟨(k a D m).1, (h.meets fit D).2 (k a D m).2⟩⟩, ?_⟩
  have any {f g : Constraint → Bool} (k : ∀ x ∈ B.items, f x.2 = g x.2) (x) : (B.items.lookup x).any f = (B.items.lookup x).any g := by
    cases e : B.items.lookup x; rfl
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e; exact k (x, _) (by simp [e])
  have : B.bitOfName R r = B.bitOfName R' r := funext (any (h.bit fit room ok))
  unfold ConstraintSet.revealed; rw [this]
end Run.Equivalent
end KL.Eval
