-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Earlier.VerifierDescription
import Proofs.Earlier.WithBits
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Prover descriptions that allow renewals.** A prover description for a length variant of a verifier description _allows_ $n$ renewals with $m$ batches on each copy if the following conditions hold.

- The prover programs for the link IOP pass their validity check.
- $n \le 2^{15}$, unless another bound is stated, and $n s \le t$. Over the two secrets, $s$ is the largest number of symbols of the word that the link's first attempt opens (`symbolsOpened`), and $t$ is the least number of the word's tails that the commit IOP leaves (`tailsLeft`).
- A copy suffices for at least $m$ batches (`batchesPerCopy`). -/
def AllowsLinks (T : KL.Klv.Papers)
    (proverDescription : KL.Klv.Scrolls)
    (n m : ℕ) (most : ℕ := 2 ^ 15) : Prop :=
  let opened ofSafeguard := symbolsOpened
    (listedOneTimeProgram T proverDescription ofSafeguard
      true).moves.1 1
  let left ofSafeguard :=
    tailsLeft T proverDescription ofSafeguard false 1
  KL.Klv.honestLinks T proverDescription ∧
    (n ≤ most ∧ n * max (opened false) (opened true) ≤
      min (left false) (left true)) ∧
    m ≤ batchesPerCopy T proverDescription

/-! **Prover setups that allow renewals.** A prover setup (`ProverSetup`) allows $n$ renewals with $m$ batches on each copy if the prover description of length variant $0$ does (`AllowsLinks`). -/
def ProverSetup.Renews {models}
    {verifierDescription : ParsedVerifierDescription models}
    {own} (proverSetup : ProverSetup verifierDescription own)
    (renewals batches : ℕ) :
    Prop :=
  AllowsLinks (verifierDescription.contents 0).schedules
    (proverSetup.description 0)
    renewals batches

end Statements
