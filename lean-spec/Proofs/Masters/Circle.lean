-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.MasterSound.Check
import Proofs.Masters.Defs

/-! The numbers and matrices of a tie. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements Proofs.Prover HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted)
open KL.Final (Footing JoinedBy)
open Top (tapeOf)
open Counts (opens_eq serves_eq)

section
variable {files : ParsedVerifierDescription} {plans : KL.Klv.Scrolls} {setup : KL.Final.Setup} {F : Footing setup}
  {x : files.iop.Secrets → setup.Weights × setup.Safeguard} {T : Statements.Tables files} (G : Grounded plans F T x) (E : SameWeightsProverDescription files plans) {σ : Fill} {r}

theorem told_eq : (G.tie E σ r).told =
    (E.sameWeights.contents.half false, KL.Bridge.drawnKinds E.sameWeights.joint.schedules.kinds (KL.Bridge.movesOf (E.sameWeights.contents.half false)), r.1, r.2.1) := by
  obtain rfl := G.base; rfl

theorem places_eq : (G.tie E σ r).places = batchOpens E.sameWeights.joint.schedules := by
  obtain rfl := G.base; exact (opens_eq _).symm

theorem tie_serves : (G.tie E σ r).plansOf.serves = batchesPerCopy E.sameWeights.joint.schedules E.joint := by
  obtain rfl := G.base
  exact (congrArg (fun X => (KL.Bond.scrolls false X E.own).serves E.sameWeights.joint.schedules.pair) G.scrolls).trans (serves_eq _ _).symm

theorem clip_master (E : SameWeightsVerifierDescription files) (matrix : E.reference.Secret) :
    KL.clip (E.contents.half false).shape (arrayOf matrix) = arrayOf matrix := by
  exact Proofs.Setup.clip_arrayOf matrix

theorem matches_iff (secrets y) : (G.tie E σ r).Matches (x secrets) y ↔ KL.clip (E.sameWeights.contents.half false).shape y = y ∧ E.sameWeights.Matches secrets.1 y := by
  unfold JoinedBy.Matches
  rw [G.weights]
  exact Iff.rfl
end

end Proofs.Masters
