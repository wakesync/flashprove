-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Earlier.HonestService
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The reduced soundness error.** The _reduced form_ of the soundness error for $k$ proofs (`soundnessErrorForMany`) has $31 k / 2^{125}$ in place of the second term. -/
def reducedError (n k : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := n + 2 ^ 49 * k
  n / 2 ^ 128 + 31 * k / 2 ^ 125 +
    16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **The protocol for some of the length variants.** The _protocol for_ some of the length variants of a verifier description is its protocol (`ParsedVerifierDescription.iop`), except that its online IOP rejects at the batch layouts of all other length variants, and a valid output must be well formed (`Parameters.WellFormed`) for one of these length variants. -/
def ParsedVerifierDescription.iopFor
    (verifierDescription : ParsedVerifierDescription)
    (variants : Finset (Fin (verifierDescription.last + 1))) :
    HolographicProtocol :=
  { verifierDescription.iop with
    onlineBatch p :=
      if p.1 ∈ variants then verifierDescription.iop.onlineBatch p
      else fun _ _ _ _ _ => .reject
    ValidOutput w x y := verifierDescription.iop.ValidOutput w x y ∧
      ∃ i ∈ variants,
        (verifierDescription.parameters i).WellFormed x y }

/-! **Length variants of small error.** The validity checks of a length variant of a verifier description (`ParsedVerifierDescription`) compute a rational number, which the implementation defines. Informally, it adds up the soundness errors of all rounds of the length variant's IOPs, each divided by $2^d$ if the round asks for $d$ bits of work. The length variant _has small error_ if this number is at most $15 / 2^{124}$. The validity checks ensure only $23 / 2^{124}$, and only a run shows that a length variant has small error. -/
def ParsedVerifierDescription.HasSmallError
    (verifierDescription : ParsedVerifierDescription)
    (i : Fin (verifierDescription.last + 1)) : Prop :=
  ∃ result ∈ (verifierDescription.variant i).ahead (),
    result.credited (verifierDescription.contents i).schedules ≤
      15 / 2 ^ 124

end Statements
