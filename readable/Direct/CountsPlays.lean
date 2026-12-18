-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A run of the text counts right. -/
import Direct.Counts
import Direct.Played
import Direct.Finish
namespace Readable
open KL List
theorem finish_counted {s s' P} (run : finish s = .ok P s') (h : Tallied s.counts s.steps.toList s.tosses.toList 0) : P.Counted := by
  obtain ⟨-, -, fed, orders, -, o, rfl⟩ := finish_ok run
  have a := h.like (l' := (s.program fed orders).steps) (ts' := (s.program fed orders).tosses) (c' := s.counts)
    (by cases e : s.delegated <;> simp [Transcript.program, e, Step.counted]; simp [← filter_append]) rfl 1
    (forall₂_map_right_iff.2 (forall₂_same.2 fun t _ => by unfold Toss.padded; split <;> simp [Toss.strings]))
  have len : ((s.program fed orders).arranged orders).tosses.length = (s.program fed orders).tosses.length := by simp [Program.arranged_eq, ← o.length_eq]
  rw [Program.Counted, len, Program.arranged_eq]
  rw [zero_add, mul_one] at a
  exact a.like (by rw [filter_map]; generalize Program.steps _ = l; induction l with | nil => rfl | cons x l ih => cases x <;> simp_all [Step.renamed, Step.counted, filter_cons]) rfl 0 (by
    unfold Program.Orders at o; generalize Program.tosses _ = ts, orders.toList = os at o
    induction o with | nil => exact .nil | cons u _ ih => exact .cons ⟨rfl, rfl, (((Toss.moved _ u).rest.2.2.map _).sum_eq).le⟩ ih)
namespace Direct
variable [Setting]
def Script.Counted (c : Script) : Prop := Tallied c.counts c.steps.toList c.tosses.toList 0
theorem Plays.counted {last result c ω t} (h : Plays last result c ω t) (k : c.Counted) : last.Counted := by
  have same {ts : List Toss} : Forall₂ (fun t t' : Toss => t'.work = t.work ∧ t'.risks = t.risks ∧ t'.strings ≤ t.strings + 0) ts ts := forall₂_same.2 fun _ _ => ⟨rfl, rfl, le_rfl⟩
  have named {c : Script} (k : c.Counted) : c.named.Counted := k.like (c' := c.named.counts) rfl rfl 0 same
  have emit {c : Script} {x} (k : c.Counted) (nd : x.isDraw = false) : (c.emit x).Counted := by simpa [Script.Counted, Script.emit] using k.emit nd
  induction h
  case accept => exact k
  case send ih => exact ih 0 (emit (x := .send ..) (named k) rfl)
  case commit ih => exact ih 0 (emit (x := .commit ..) (named k) rfl)
  case query ih => exact ih 0 (emit (named k) rfl)
  case pick ih => exact ih 0 (emit k rfl)
  case define ih | ghost ih => exact ih (emit k rfl)
  case draw ih => exact ih (by simpa [Script.Counted, Script.emit] using k.draw)
  case handOver ih => exact ih 0 (named k)
  case made ih =>
    refine ih ((named k).like rfl rfl 0 (forall₂_iff_get.2 ⟨by simp [Script.named], fun i _ _ => ?_⟩))
    simp only [Script.named, get_eq_getElem, Array.getElem_toList, Array.getElem_modify]; split <;> exact ⟨rfl, rfl, le_rfl⟩
  case index ih => exact ih 0 0 (k.like (l' := []) (filter_eq_nil_iff.2 fun x m => by have := ‹∀ x ∈ Script.steps _, _› x (by simpa using m); cases x <;> simp_all [Step.counted]).symm rfl 0 same)
  case strings c _ _ _ _ _ _ some _ _ few _ ih =>
    obtain ⟨ts, t, e⟩ := Array.exists_push_of_ne_empty some
    have m f : c.tosses.modify (c.tosses.size - 1) f = ts.push (f t) := by rw [e]; ext1 <;> simp [Array.getElem_modify, Array.getElem_push] <;> grind
    refine ih 0 ?_
    simp only [Script.Counted, Script.run, Script.last, m] at few k ⊢
    simp only [e] at few k ⊢
    simpa using Tallied.run (by simpa using k) (by simpa [Toss.risk] using few)
  all_goals rename_i ih; first | exact ih k | exact ih 0 k
/-- **The counts of a finished program.** -/
theorem plays_counted {α β} [Sem α β] {m : P α} {v : V β} {choices a s s' X} (h : den .bare m v) (run : m (opening choices) = .ok a s) (done : finish s = .ok X s') (clean : s.clean) : X.Counted :=
  finish_counted done ((played (out := fun _ => []) h run (fun _ _ _ => .nil) (run_clean h run clean)).counted .start)
end Direct
end Readable
