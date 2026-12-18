-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.JudgePrograms
import KL.FinalOnceJudgeAny
import Proofs.Earlier.Judges
import Proofs.Earlier.PickedDescriptions
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Picked judge models.** A _picked judge_ $J$ consists of the following, like a picked verifier description (`PickedVerifierDescription`).

There are a judge model (`Judge`), and named byte strings from which it is read (`Judge.ReadFrom`).
There are the same byte strings, with the same condition (`HolographicProtocol.IndicesApart`). -/
structure PickedJudge where
  judge : Judge
  texts : KL.Main.Sources
  read : judge.ReadFrom texts
  (label label' proofLabel proofLabel' : Bytes)
  (description indexLabel specDigest : Bytes)
  commitIndexLabels : Option (Bytes × Bytes)
  apart : (judge.iop.withSeparators label label' proofLabel proofLabel'
    (fun _ => description) (fun _ => indexLabel)
    commitIndexLabels).IndicesApart

/-! **The protocol of a picked judge model.** The _protocol_ of $J$ is the judge model's (`Judge.iop`), with the strings in the same places as for a picked verifier description. -/
def PickedJudge.iop (J : PickedJudge) : HolographicProtocol :=
  let P := J.judge.iop
  P.withSeparators J.label J.label' J.proofLabel J.proofLabel'
    (fun _ => J.description) (fun _ => J.indexLabel) J.commitIndexLabels

/-! **A judge model's validity check of digests.** The _validity check of digests_ of $J$ is the check of hashes (`checkHashes`) with these strings, and with the model block, the constraint block and the whole of the judge model's text. -/
def PickedJudge.validateDigests (J : PickedJudge) :
    DeterministicAlgorithm Bool :=
  checkHashes J.judge.contents J.texts
    ⟨J.label, J.label', J.proofLabel, J.proofLabel',
      fun _ => J.description, fun _ => J.indexLabel,
      fun _ => J.specDigest, J.commitIndexLabels⟩
    (KL.Dsl.modelText J.judge.description)
    (KL.Says.Judging.part J.judge.description)
    J.judge.description

end Statements
