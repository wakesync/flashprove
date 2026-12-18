-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/TieIop/Costs.lean: the lemmas point_costs and silent_commitment, for what a check costs in a good log with a bad moment.
-/
import FaceProof.TieIop.Files
import FaceProof.RoundEach
import FaceProof.TryingEach
import FaceProof.FrontQ.CostBatch

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {h : Hash} {H : Log}

section part
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} (Z : Family Name) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H)
  {sampleError B : ℝ≥0∞} {Sep : Oracle → Bytes → Prop} (ok : part.anchor.2.Regular) (small : sampleError ≤ Z.bound)
  (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
    part.pointSpot Sep sampleError ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
  (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
include good bad ok small start' place'

theorem point_costs {tree : Bytes} (lt : tree.length = 32) (lg : Logged h H (asks h (part.point tree))) :
    ((asks h (part.point tree)).map (Z.weight (short (fn h)) H)).sum ≤ sampleError := by
  have e : Reading.asked h ((sampling Name).start part.sampleLabel (tree ++ part.sampleFrame) []) [] = asks h (part.point tree) :=
    (does_sampling (part := part) tree []).2
  have := Z.start_costs good bad [] (rounds := sampling Name) (label := part.sampleLabel) (statement := tree ++ part.sampleFrame) (roots := [])
    (file := []) (errors := [sampleError]) (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (by simp)
    ⟨by decide, by simpa using small, fun _ => trivial⟩ (fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree := first_digAt _ [] _ _ rfl lt
      rw [start', Committed.pointSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (place' _))) ok, xt]
      rfl) (e ▸ lg)
  rw [e] at this
  simpa using this

omit [DecidableEq Name] good bad ok small start' place' in
theorem silent_commitment (root : Bytes) : Silent (asks h (part.commitment root)) := by
  rw [asks_commitment]
  exact silent_append.2 ⟨silent_fileHashes part, silent_cons.2 ⟨by rw [Committed.input, use_tagged (by omega)]; omega, silent_nil⟩⟩
end part

end FlashProve.Compiler
