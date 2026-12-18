-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RequestSound
import Proofs.Iop.Accepted
import Proofs.Iop.Binding
import Proofs.Outputs.Equiv
import Proofs.Verdicts.Defs

/-! The page's soundness games at `files.iop` are the implementation's at `files.rooms`, for every extractor
and error. With one room they are also the implementation's at that room's setup. `pull` carries an
extractor to the page's types. -/

attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer
noncomputable section
namespace Statements.ParsedVerifierDescription
open Proofs.Games
open VerifiableInference (SoundForWith SoundAdaptiveAtEachWith VerdictsSoundAdaptiveAtEach Binds)
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope)

theorem extractor_eq [files.Faithful] : files.extractor = pull files.weightsEquiv files.rooms.extractor := funext₂ files.extractor_map
theorem lifts [files.Wide] : Lifts files.extractor files.weightsOf files.rooms.extractor := files.extractor_of
theorem safeguardExtractor_eq [files.Wide] : files.safeguardExtractor = pull files.safeguardEquiv files.rooms.safeguardExtractor := rfl

theorem bitCheckAgrees : BitCheckAgrees files.iop files.rooms.onceBitCheck files.srcProof id fun p v => (files.placementEquiv p, v) :=
  ⟨files.bitCheckTest_iff, files.bitCheckSlot_eq, fun h c π e => congrFun (files.readEvidence_eq h c π e), fun _ => Prod.mk_right_injective _⟩

theorem bitCheckSomeAgrees : BitCheckAgrees files.iop files.rooms.onceBitCheckSome files.srcProof id (fun p v => (files.placementEquiv p, v)) false :=
  ⟨files.bitCheckTest_iff, files.bitCheckSlot_eq, fun h c π e => congrFun (files.readSome_eq h c π e), fun _ => Prod.mk_right_injective _⟩

theorem isReading_of_accepted [files.Wide] (V : files.VerdictsAgree) (p x y) (yes : Acceptable files.iop p x y) (w g v) :
    files.rooms.IsOnceReading w (files.safeguardEquiv g) x y (files.placementEquiv p, v) ↔ v = files.iop.bits p (files.weightsOf w) g x y :=
  have ⟨_, _, _, yes⟩ := yes
  V.isVerdict p _ g _ _ (files.arrayOf_weightsOf w).symm rfl x y (files.valid_of_verify yes).2 v

theorem valid_of [files.Wide] (O : files.OutputsAgree) (v x y) : files.iop.ValidOutput (files.weightsOf v) x y ↔ files.rooms.ValidOutput v x y :=
  O.validOutput (files.arrayOf_weightsOf v).symm x y

theorem soundWith_of [files.Wide] (O : files.OutputsAgree) (prover) {ε} (src : SoundForWith (files.rooms.onceSystem prover) files.rooms.extractor files.rooms.ValidOutput ε) :
    SoundWith files.iop files.extractor ε :=
  soundWith_of_lifts (S := files.rooms.onceSystem prover) files.srcProof files.verify_eq files.lifts (files.valid_of O · · · |>.2) src

theorem soundForManyWith_of [files.Wide] (O : files.OutputsAgree) (prover) {ε}
    (src : SoundAdaptiveAtEachWith (files.rooms.onceSystem prover) files.rooms.extractor files.rooms.ValidOutput anyPrompts ε) :
    SoundForManyWith files.iop files.extractor ε :=
  soundForManyWith_of_lifts (S := files.rooms.onceSystem prover) files.srcProof files.verify_eq files.lifts (files.valid_of O · · · |>.2) src

theorem soundOnRequests_of [files.Wide] (O : files.OutputsAgree) (V : files.VerdictsAgree) {E' ε}
    (src : VerdictsSoundAdaptiveAtEach files.rooms.onceBitCheckSome anyPrompts files.rooms.extractor E' (KL.Final.OnRequests.Proof.BothIn files.rooms) ε) :
    SoundOnRequests files.iop files.extractor (pull files.safeguardEquiv E') ε :=
  soundOnRequests_of_lifts files.bitCheckSomeAgrees _ files.lifts (fun p x y yes w g v k => ⟨(files.valid_of O w x y).2 k.1, (files.isReading_of_accepted V p x y yes w g v).1 k.2⟩) src

/-- The implementation's soundness theorems name a prover that they don't use. -/
def idleProver : (files.rooms.setup 0).KeyedProver :=
  (.done (fun _ => 0, fun _ => []), fun _ _ _ _ => .done (IndexKey.proof {} (KL.Final.Proof.facts (files.rooms.setup 0)).2.1.some .empty))

def idleRoomsProver : files.rooms.KeyedProver :=
  (files.idleProver.1, fun _ _ _ _ => .done (IndexKey.proof {} ⟨0, (KL.Final.Proof.facts (files.rooms.setup 0)).2.1.some⟩ .empty))

section sole
variable (one : files.last = 0)

include one

end sole
end Statements.ParsedVerifierDescription
