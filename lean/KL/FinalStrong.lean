-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStrong.lean: what a reply at the client's bar is, and what scores tell. -/
import KL.FinalMore
import KL.Entry
import KL.Guess
namespace KL.Ends.Request
open Finset Main
theorem bar_low {r : Request} (h : Entry.Bar r) : r.G ≤ 192 * r.replyLength := by
  unfold Entry.Bar at h
  have key : ∃ c, 4 * c = [0, 4, 8, 16, 32, 64].getD (r.scoreClass % 7) clip := by
    have : r.scoreClass % 7 < 7 := Nat.mod_lt _ (by omega)
    generalize r.scoreClass % 7 = k at this ⊢
    interval_cases k
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨8, rfl⟩, ⟨16, rfl⟩, ⟨704, rfl⟩]
  obtain ⟨c, hc⟩ := key
  have e : r.G = 4 * min (r.replyLength * 704) ((r.replyLength + 128) * c) := by
    unfold G; rw [← hc]; unfold clip; have : (r.replyLength + 128) * (4 * c) = 4 * ((r.replyLength + 128) * c) := by ring
    omega
  omega
/-- **A reply that passes the bar** has a mean gap of at most 192, gaps counted up to 2,816, and at most 3 in 44 of its tokens reach that. With one race a gap is in 2^-10 nats. -/
theorem bar_near {r : Request} {D : Sampler} {Z : Terms} (passes : Entry.Bar r) (valid : r.Valid Z) (exact : D.Exact Z.vocabulary) (scored : r.ScoredBy (r.gaps D)) :
    (∀ t ∈ r.judged, 0 ≤ r.gaps D t) ∧ ∑ t ∈ r.judged, min (r.gaps D t) clip ≤ 192 * r.replyLength ∧ 44 * #{t ∈ r.judged | clip ≤ r.gaps D t} ≤ 3 * r.replyLength := by
  have hv : 0 < Z.vocabulary := by have := valid.2.2.2.1 _ (List.getElem_mem (show 0 < r.text.length from valid.1.trans valid.2.1)); omega
  have g (t) : 0 ≤ r.gaps D t := (exact (r.text.take (t + 1)) r.temperature (r.noise t) _ (Request.token_lt hv valid.2.2.2.1 (t + 1))).1
  have total : ∑ t ∈ r.judged, min (r.gaps D t) clip ≤ 192 * r.replyLength := scored.1.trans (by exact_mod_cast bar_low passes)
  refine ⟨fun t _ => g t, total, ?_⟩
  have few : (#{t ∈ r.judged | clip ≤ r.gaps D t} : ℤ) * clip ≤ ∑ t ∈ r.judged, min (r.gaps D t) clip := by
    rw [card_eq_sum_ones, sum_filter]; push_cast; rw [sum_mul]
    refine sum_le_sum fun t _ => ?_
    have := g t
    split_ifs with h
    · rw [one_mul, min_eq_right h]
    · rw [zero_mul]; exact le_min this (by simp)
  have := few.trans total
  unfold clip at *; push_cast at *; omega
end KL.Ends.Request
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Main FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable (setup : Setup)
/-- **The output is near the function's own.** Its mean gap is at most 192, gaps counted up to 2,816, and at most 3 in 44 of its tokens reach that. A gap is in 2^-10 nats, so these are 3/16 and 2.75 nats. -/
def Near (weights : setup.Weights) (prompt output : List Token) : Prop := ∃ function ∈ weights.function,
  let r := request prompt output; let gap := r.gaps (function.sampler weights.tensors)
  (∀ t ∈ r.judged, 0 ≤ gap t) ∧ ∑ t ∈ r.judged, min (gap t) Request.clip ≤ 192 * r.replyLength ∧ 44 * (r.judged.filter fun t => Request.clip ≤ gap t).card ≤ 3 * r.replyLength
theorem validOutput_near (weights : setup.Weights) {prompt output : List Token} (valid : setup.ValidOutput weights prompt output) (passes : Entry.Bar (request prompt output)) : Near setup weights prompt output := by
  obtain ⟨fit, P, m, scored⟩ := valid
  have same := (Proof.facts setup).2.2.2.2.2 P (List.mem_of_getElem? m)
  have v : P.ends.vocabulary = setup.schedules.terms.vocabulary := congrArg (·.vocabulary) same
  exact ⟨P, m, Request.bar_near passes fit.2.2 (v ▸ P.exact weights.tensors) scored⟩

end KL.Final
