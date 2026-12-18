-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Top.lean: the statements, for every function and all programs that the kernel accepts and that are fixed before the hash function.
A batch's schedule or layout named by the prover: FamilyCards, Modes. Scores, closed errors, valid weights: TopHide. Links: LinkZk.
Completeness and hiding speak of the batches that W admits; the hiding error says nothing past H.serves batches (TopHide.Sized). -/
import KL.TailOk
import KL.Modes
import KL.WorkSeeds
namespace KL.Top
open FlashProve FlashProve.Compiler VerifiableInference _root_.KL.System
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {S : System p} {H : Plans} {W : Witness S} {round all : ℚ≥0} {certs : List TailCert} {tails : Tails}

/-- What soundness asks: the kernel's yes and count, two debts of the function, and the distance of the check matrices. -/
structure Checked (S : System p) (round all : ℚ≥0) : Prop where
  accepts : S.accepts
  count : S.within round all
  oneSetting : S.OneSetting
  forcing : S.Forcing
  distance : Certified S.toGround S.certs
/-- What hiding and completeness ask: the kernel's yes to programs and plans, two debts of the function, and the tails of the check sums that first attempts hope to fit. -/
structure Planned (S : System p) (H : Plans) (W : Witness S) (certs : List TailCert) (tails : Tails) : Prop where
  accepts : S.accepts
  plans : H.accepts S.toPrograms
  hopes : H.tailed S.toPrograms certs tails
  sizes : S.small ∧ S.light
  oneSetting : S.OneSetting
  total : S.Total H W
  overflow : Tailed S.toGround certs
theorem Planned.rare (h : Planned S H W certs tails) (T proof first) : S.Rare H W T proof first true (up tails.count) :=
  S.rare_of_tails H W T proof first h.accepts h.plans h.hopes h.oneSetting h.total h.overflow
end KL.Top
