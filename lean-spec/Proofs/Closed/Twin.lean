-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FamilyOfChecker
import Proofs.Extra.EqualRun

/-! A same-weights description that is given as a term. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Extra.Equal

structure ClosedTwin (V : ParsedVerifierDescription) extends SameWeightsVerifierDescription V where
  indexCommitment : ByteArray
  slots : contents.papers.slots = 1
  bits : contents.papers.verdicts = 1
  kinds : let T := (V.contents 0).schedules; KL.Bridge.drawnKinds contents.papers.kinds (KL.Bridge.movesOf T.model) = KL.Bridge.drawnKinds T.kinds (KL.Bridge.movesOf T.model)

namespace ClosedTwin
variable {V} (t : ClosedTwin V) (d : VerifierDescription)
abbrev E := t.toSameWeightsVerifierDescription
def files : SameWeightsDescription := ⟨⟨fun _ => none, .empty, none, "", t.contents.proofs, [], [], t.indexCommitment⟩, ""⟩
abbrev Plans (y : ProverDescription × KL.Klv.Scrolls) : Prop := t.E.Passes (used d y.1 V 0) y.2 (.replicate 11 0, [0])
/-- **The protocol**, beside the closed protocol with the files d, with all labels as constants. -/
def protocol : SameWeightsProtocol (ProverDescription × KL.Klv.Scrolls) where
  toKeyed := interp d t.files V t.E
  compared := comparedBy V (some t.E)
  checkSeparators x y := pure (x = ownLabels V ∧ y = ownThree t.contents)
  publishedSeparators := ownThree t.contents
  proofs y := if t.Plans d y then some ((KL.Bond.scrolls false (used d y.1 V 0) y.2).serves t.E.joint.schedules.pair) else none
end ClosedTwin

/-- Named members of the family behind a door, each with its twins. -/
structure Twinning [KL.Final.Intake] where
  Name : Type
  member : Name → PublicParameters flashProveChecker
  V : Name → ParsedVerifierDescription
  chosen : ∀ i, Chosen (member i).description (V i)
  Twin : Name → Type
  twin : ∀ {i}, Twin i → ClosedTwin (V i)
namespace Twinning
variable [KL.Final.Intake] (z : Twinning)
abbrev served : ProtocolFamily := ⟨z.Name, ProverDescription, fun i => flashProveTranslator.family.protocol (z.member i)⟩
abbrev family : SameWeightsFamily z.served := ⟨z.Twin, KL.Klv.Scrolls, fun {i} x => (z.twin x).protocol (z.member i).description⟩
end Twinning
end Proofs
