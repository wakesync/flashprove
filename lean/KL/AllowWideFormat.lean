-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideFormat.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowWideForward
import KL.AllowWideBack
import KL.AllowWideSeen
namespace Allow.WideEq
open KL KL.Spec
attribute [local instance] Menu.Depth.reach
/-- **The plain condition on the wide family is the implementation's format** (KL/CondWide), in the short and the long class. -/
theorem wide_format [Menu.Depth] [Served] {B} (parted_ok : Menu.parted K Broad.family B) {W : Tensors} (T : Menu.broad.Tidy W) (small : ∀ i k l, 2 * |W i k l| < Spec.prime) : Menu.broad.Format W ↔ Own (K.seen W) := by
  have T : Broad.family.Tidy (K.seen W) := Menu.tidy_seen parted_ok T
  refine ⟨own_of T, format_to T fun i k l => ?_⟩
  show 2 * |K.see (ofWeights W) ⟨.weight, i, k⟩ l| < _
  unfold Menu.Parts.see
  repeat' split
  all_goals first | exact small .. | norm_num [prime_val]
end Allow.WideEq
