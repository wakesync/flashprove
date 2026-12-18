-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How many proofs a copy serves. -/
import Direct.Counted
namespace Readable.Key
open KL KL.Klv List
def proofs (K : Key) : ℕ := (min K.weights.skipped K.safeguard.skipped - 16) / max K.batch.counts.first K.batch.counts.second
theorem Budgeted.proofs_le {K : Key} {N H A} (b : K.Budgeted H) (X : Scrolls) (few : ∀ t ∈ [X.model, X.guard, X.link, X.guardLink], ∀ f ∈ [KL.given, copy], t.1.view.points [] f ≤ 16) :
    K.proofs ≤ X.serves (K.papers N H A).pair := by
  obtain ⟨o, -, m⟩ := b.measured (N := N) (A := A)
  have y := (of_decide_eq_true b.small).2.2.2.2.2.2.2; simp only [forall_mem_cons] at y few
  have a0 := (o false false).2.sums; have a1 := (o false true).2.sums; have a2 := (o true false).2.sums; have a3 := (o true true).2.sums; have a4 := m.sums
  simp only [side, Committed.program, cond, if_true, Bool.false_eq_true, if_false] at a0 a1 a2 a3
  let room (C : Committed) (t : Tries Scroll) g l := (C.code C.symbols).reach C.tails - (t.1.view.points [] copy + asked (K.onceMoves N H A g l) copy)
  show _ ≤ min (min (room K.weights X.model false false) (room K.safeguard X.guard true false)) (min (room K.weights X.link false true) (room K.safeguard X.guardLink true true)) /
    max (asked (K.batchMoves N H A) KL.given) (max (asked (K.batchMoves N H A) guardWord) 0)
  simp only [room, Code.reach, Committed.code, codeOf]
  erw [if_neg (show K.weights.skipped ≠ 0 by omega), if_neg (show K.safeguard.skipped ≠ 0 by omega)]; exact Nat.div_le_div (by omega) (by omega) (by omega)
end Readable.Key
