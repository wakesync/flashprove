-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Outputs.Exact
import Proofs.Standard.Groups
import Proofs.Surface.Digests

/-! The rule for groups. Most clauses are the implementation's `NearGroup`. Those on exceptional records come from `group_asks`. -/

namespace Proofs.Groups
open KL.Final KL.Final.Ruled KL.Reading
open Statements (sampleOf recordPrompt)

theorem toList_eq (b : ByteArray) : b.toList = Quick.Run.L b := by
  have loop (k) : ∀ i r, i + k = b.size → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    induction k with
    | zero => intro i r e; rw [ByteArray.toList.loop, if_neg (by omega), List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    | succ k ih =>
      intro i r e
      have lt : i < b.data.size := by simp; omega
      rw [ByteArray.toList.loop, if_pos (by omega), ih _ _ (by omega), List.drop_eq_getElem_cons (i := i) lt,
        show b.get! i = b.data[i] from getElem!_pos b.data i lt]
      simp
  exact loop b.size 0 [] (Nat.zero_add _)

theorem prompt_eq (r : Line) (c) : recordPrompt r.toOwn c = r.promptAt c := by
  simp only [recordPrompt, toList_eq, Statements.number_eq_old]; rfl

theorem asked_eq (r : Line) : r.asked.promptLength = r.prompt.length ∧ r.asked.length = r.prompt.length + r.reply.length := by
  have : r.asked.promptLength = r.prompt.length := by simp [Line.asked, KL.Ends.request, Line.promptAt, KL.Entry.Own.words]; omega
  exact ⟨this, this ▸ (atClass r 0).2⟩

theorem row_proved {r : Request} {i} (proved : 0 < (row r i).a) : let g := (r.score.getD (0, 0, 0)).1
    ((row r i).a = 6 ↔ min (2816 * r.reply.length) (64 * (r.reply.length + 128)) < g) ∧ r.reply ≠ [] ∧ r.ending ≠ "" ∧
      (r.ending = "finished" → r.reply.length = 1 → g = 0 ∨ (r.score.getD (0, 0, 0)).2.2 = 1) := by
  have k (g n : ℕ) : ([1, 2, 3, 4, 5].find? fun a => g ≤ 4 * price n a).getD 6 = 6 ↔ min (2816 * n) (64 * (n + 128)) < g := by
    simp only [List.find?, price]
    repeat' split
    all_goals simp only [decide_eq_true_eq, decide_eq_false_iff_not, Option.getD_some, Option.getD_none, true_iff] at * <;> omega
  simp only [row] at proved ⊢
  generalize r.score.getD (0, 0, 0) = s at proved ⊢
  split at proved; swap; · omega
  rename_i p
  rw [if_pos p]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at p
  refine ⟨k _ _, List.ne_nil_of_length_pos p.1.2, by simpa using p.1.1.2, fun f n => ?_⟩
  have q := p.2
  rw [beq_iff_eq.2 f, beq_iff_eq.2 n] at q
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at q
  exact q.2.symm

variable {R : Record}

theorem numbers_eq (c) (prompt output : List ℕ) : let q := KL.Ends.request (c :: prompt) output
    (q.G, q.K, q.E) = Statements.scoreNumbers c output.length := by
  have : (KL.Ends.request (c :: prompt) output).replyLength = output.length := by
    simp [KL.Ends.request, KL.Ends.Request.replyLength, KL.Ends.Request.length]
  simp only [KL.Ends.Request.G, KL.Ends.Request.K, this, Statements.scoreNumbers, Nat.mul_comm 2816]; rfl

theorem sample_eq (passes : R.Passes) {τ} (m : τ ∈ [0, 256]) : sampleOf R τ = R.picked τ := by
  rw [Statements.sampleOf_eq_old]
  have apart : ((R.lines.zipIdx 1).map (·.2)).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' ..
  unfold Statements.sampleOf_old Record.picked; rw [(rows_eq passes).2]; simp only [Surface.lot_eq]; rw [List.filter_filter]
  generalize R.lines.zipIdx 1 = l at *
  refine congrArg _ (List.filter_congr fun y listed => ?_)
  have picks : y.2 ∈ picks ((l.filter (!·.1.probe)).map (rowAt R)) R.salt ↔ !y.1.probe ∧ y.1.temperature ∈ [0, 256] ∧
      ∀ z ∈ l, !z.1.probe → z.1.temperature ∈ [0, 256] → R.label z.1.prompt = R.label y.1.prompt → lotOf R.salt y.2 ≤ lotOf R.salt z.2 := by
    simp only [mem_picks, List.forall_mem_map]; simp only [List.mem_map, exists_exists_and_eq_and, List.mem_filter, (kinds _).2.2, and_imp]
    exact ⟨fun ⟨x, a, b, c⟩ => by cases List.inj_on_of_nodup_map apart a.1 listed b; exact ⟨a.2, c⟩, fun c => ⟨y, ⟨listed, c.1⟩, rfl, c.2⟩⟩
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, picks, List.mem_filter, and_imp]
  tauto

end Proofs.Groups
