-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/ListDecodingCodes.lean: the coding theorems under the soundness error, for Reed-Solomon codes of any length n,
dimension k and field, at an agreement a above Johnson's, a ^ 2 > n (k - 1). All are proved; none is a hypothesis.
Mutual correlated agreement is ArkLib's theorem (Library/ThirdParty/ArkLib, commit 2817d8c7, Apache-2.0:
exists_johnson_line_exactCorrelatedPair, johnsonExceptionCount_lt_closed), carried to tables in HashCoreProof/RS/Tight.
By a reading its event is that of Theorem 4.6 of ePrint 2025/2055 for two words. The count is not the paper's, which has
a fifth power and ρ ^ (3 / 2), but ArkLib's smaller one. By hand the paper's count is more than the proof takes: about
2 ^ 57 at the table of the model and 2 ^ 60 at trees against 2 ^ 52, 2 ^ 64 at the first level against 2 ^ 62. The list size is Johnson's count.
In the library the lines of both fields go through RS.rows_tightAt and tightBound_le,
the lists through RS.johnson_count;
that is a reading, not a statement here.
Not here: agreements at or below Johnson's, curves of higher degree, the sketch's code (no Reed-Solomon code), and what
these counts cost in a proof.
-/
import FaceProof.RegimeCodes

set_option autoImplicit false

namespace FlashProve.Final
open Regime

section
variable {K Row : Type} [Field K] {n k a : ℕ} {points : Fin n → K} (distinct : Function.Injective points)
include distinct

/-- **Mutual correlated agreement up to the Johnson bound**, for tables of any number of rows (one row: two words). -/
theorem mutualCorrelatedAgreement [Finite K] [Finite Row] (dimension : 2 ≤ k) (radius : a < n)
    (johnson : n * (k - 1) < a ^ 2) (first second : Row → Fin n → K) :
    ((badChallenges points k a first second).ncard : ℝ) ≤ challengeBound n k a :=
  agreement_bound distinct dimension radius johnson first second

/-- **The size of a list**, for tables of any number of rows. -/
theorem listSize (dimension : 1 ≤ k) (radius : a ≤ n) (johnson : n * (k - 1) < a ^ 2) (table : Row → Fin n → K) :
    (nearWords points k a table).encard ≤ johnsonListBound n k a :=
  list_bound distinct dimension radius johnson table
end

/-- The closed form that the verifier's tests of sizes use. -/
theorem challengeBound_le {n k a slack m : ℕ} (dimension : 2 ≤ k ∧ k ≤ n) (radius : a ≤ n)
    (multiplicity : 3 ≤ slack ∧ slack ≤ 2 * m ∧ 3 ≤ m) (above : (slack + 1) ^ 2 * (k - 1) * n ≤ slack ^ 2 * a ^ 2) :
    challengeBound n k a ≤ (2 * m + 1) ^ 3 * n ^ 2 / (3 * (k - 1)) :=
  closed_real dimension.1 radius dimension.2 multiplicity.1 multiplicity.2.1 multiplicity.2.2 above

end FlashProve.Final
