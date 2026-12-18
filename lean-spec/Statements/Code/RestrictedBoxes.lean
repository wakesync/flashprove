-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PartialProving
import Statements.Code.Earlier.RestrictedProvers
import Proofs.Family.BuiltRestricted
set_option autoImplicit false
open scoped ENNReal Classical
namespace Statements

/-! **The restricted provers of FlashProve.** For each published protocol, this gives restricted provers (`RestrictedProvers`). In the second half of the length variants of a restricted protocol, the condition of a pair implies that the tables of the proof exist. Informally, a batch is narrow if attention stays in range in all slots, layers, positions and heads, padding and unused heads included. With $m$, $s_j$ and $p_j$ as under `rounded_scores` (`KL.Eval.Bf16.Softmax`), $|m| + \lVert q \rVert \lVert k \rVert / 64 \le 126$ for all keys $k$ of the slot and head after entries are rounded up to four bits, $\sum_j p_j > 2^{-8}$, and $2^{18} m - s_j < 510 \cdot 2^{15}$, with a like bound for the next keys. -/
noncomputable def restrictedProvers (files : AuxiliaryFiles)
    (name : Published) :
    RestrictedProvers ((publishedProtocols files).protocol name).iop :=
  ⟨Proofs.restrictedAt files name, Proofs.narrowAt files name⟩

end Statements
