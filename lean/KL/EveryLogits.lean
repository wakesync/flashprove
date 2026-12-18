-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryLogits.lean: what KL/Ten's proofs give for the function of every length. -/
import KL.EveryShort
import KL.TenPass
namespace KL.Every
open Finset Spec Ints Ten
variable {S : Settings} {w : Tensors} {i : ℕ}
/-- Each row of the stream is a norm's. -/
theorem stream_row (u t) : ∃ V, stream S w u i t = (S.outer i).row (S.code.bits + 3) V := by unfold stream; cases S.longer <;> cases i <;> exact ⟨_, rfl⟩
theorem stream_input (ok : S.ok) (hi : i ≤ S.layers.size) (u t) : Input S.code (S.outer i).reach fun c => (stream S w u i t).code c / 8 := by
  have o := S.outer_ok ok hi; have := of_decide_eq_true o
  obtain ⟨V, e⟩ := stream_row (S := S) (w := w) (i := i) u t; rw [e]; exact (Norm.lengths o (by omega)).1
/-- **No logit passes its bound.** -/
theorem flat_logit (ok : S.ok) (p : S.passes) (F : (flat S).Format w) (u t) {v} (hv : v < Dims.lines) : |∑ c ∈ range ((flat S).inputs.top + 1), (flat S).out w u t c * w 0 "head/lines" [v, c]| ≤ S.logit :=
  let ⟨_, hW, e, H⟩ := F; e ▸ head_le (of_decide_eq_true (S.outer_ok ok le_rfl)).2.2.2.1 (of_decide_eq_true p).2.1 hW (H.of_all (.head _)) (stream_input ok le_rfl u t) hv
end KL.Every
