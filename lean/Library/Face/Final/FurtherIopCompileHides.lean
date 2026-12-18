-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherIopCompileHides.lean: the compiler on a family of interactive oracle proofs keeps zero knowledge.
-/
import Face.Final.FurtherCompileHides
import FaceProof.IopLaidForm
import Face.Final.FurtherIopCompile

/-!
Limits: those of FurtherCompileHides. The hiding of the proof system and the form of the compiled provers are derived from those of the protocol from which the proof system is read: the round trip proves nothing new.
The steps to hashed seeds and to the other files are stated of that protocol's compiled files, which are these.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open VerifiableInference

namespace FlashProve.Iop
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape)

/-- **Zero knowledge.** If the provers of the proof system hide, its leaves without salt cannot be guessed and the compiled provers have the form, then a service near the compiled files with an extension hides.
The premises from "read" on are those of Compiler.compile_zeroKnowledge, with its limits: seeds, names, receipts and all other files are assumed here, not shown.
One simulator, fixed from the announcement, serves all providers and weights. The conclusion is of the service before it writes claims (claimsKeepHiding adds them). It would hold of any service: given the other premises, the last two are equivalent to it up to hidingError. Only nearness ties the laws' draws to the seeded draws and their relation to the claims. The proof does not use HandedOn. -/
theorem compile_zeroKnowledge (announced : T.Announcement) (laws : Hiding provers Report) (uniform : laws.honest.Draws) {leak sizes} {bounds : HidingBounds} (limits : Limits T.Mode)
    (hides : laws.honest.Hides leak limits.admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (unguessable : laws.honest.LeavesUnguessable (layout.at family) limits.admits bounds.guess) (apart : laws.honest.Apart (layout.at family))
    (form : (laws.laidOut layout draws uniform).honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ family.safeguard.isSome)
    (valid : ∀ provider weights, laws.Valid (provers.secrets provider weights)) {Read Posted : Type} (read : List ProofFiles → Read) (post : T.Published announced → Posted)
    (extension : Extension (proofsOnly T.Mode Read Report) { T.interface announced with Published := Posted }) (sameMode : extension.mode = id)
    {file bitCheck} (handedOn : (laidOut family layout provers draws).HandedOn extension file bitCheck)
    {bound each : ℕ} (few : extension.AsksAtMost bound) (fewer : ∀ state batch ask below, (extension.part state batch ask below).QueryBound each) {distance : ℝ≥0∞} :
    let compiled := (laws.laidOut layout draws uniform).honest
    let simulator := ServiceSimulator.extend (I := proofsOnly T.Mode Read Report) (compiled.simulator.showing read) extension
    ∀ provider (same : T.announcement provider = announced) weights,
    let secrets := provers.secrets provider weights
    let served : Service (T.interface announced) := same ▸ (laidOut family layout provers draws).served (provers.laidOut family layout draws) claims other provider weights
    (served.showing post).world.Near (World.extend (I := proofsOnly T.Mode Read Report) ((compiled.service secrets).showing read).world extension) limits distance →
    simulator.AnswersConsistently (leak secrets) limits →
    ZeroKnowledgeBy simulator (served.showing post) (leak secrets) limits
      (hidingError bounds sizes family.model.copies limits.batches (limits.queries + (1 + limits.batches) * bound + limits.parts * each) + distance) :=
  let ⟨kept⟩ := compiledProversHide laws layout draws uniform hides unguessable apart
  Compiler.compile_zeroKnowledge _ _ claims other announced (laws.laidOut layout draws uniform) limits kept form
    (bitChecks.imp_right fun h => Option.isSome_map.trans (Option.isSome_map.trans h)) valid read post extension sameMode handedOn few fewer

end FlashProve.Iop
