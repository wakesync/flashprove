-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherCompileHides.lean: zero knowledge of the one compiled object: the compiler's theorem for the service.
Limits: links, front and tokenizer are not on this road; nothing is said on the architecture or on programs.
The proof of compile_zeroKnowledge does not use HandedOn; the premise keeps an extension from replacing the compiled files.
Not covered: the field prove (one request), links, the simulators' time.
-/
import Face.Final.FurtherHides
import FaceProof.ChangedRequests
import HashCoreProof.FlZ.Defs
import Face.Final.FurtherCompile
import Face.Final.FurtherZKCPArgument
import Face.Final.FurtherIopHiding

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open VerifiableInference

namespace FlashProve.Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} (family : Protocols T Safeguard Verdict) (provers : Provers family Secrets Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T) (other : OtherFiles family Tape) (provider : T.Provider) (weights : T.Weights)

omit provider weights in
/-- **A compiled service near the compiled files with an extension hides.** One simulator, fixed from the announcement, serves all providers and weights. This is compilerHides, extensionHides and the triangle
inequality, and would hold of any service: given the other premises, the last two are equivalent to the conclusion up to hidingError. So seeds, names, receipts and all other files are assumed here, not shown.
"read" and "post" say what is shown of the files on the commitments and of the published files. -/
theorem compile_zeroKnowledge (announced : T.Announcement) (laws : Hiding provers Report) {leak bounds sizes} (limits : Limits T.Mode)
    (hides : laws.honest.Hides leak limits.admits bounds) (form : laws.honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (family.protocol laws.first).safeguard.isSome)
    (valid : ∀ provider weights, laws.Valid (provers.secrets provider weights)) {Read Posted : Type} (read : List ProofFiles → Read) (post : T.Published announced → Posted)
    (extension : Extension (proofsOnly T.Mode Read Report) { T.interface announced with Published := Posted }) (sameMode : extension.mode = id)
    {file bitCheck} (_handedOn : family.HandedOn extension file bitCheck)
    {bound each : ℕ} (few : extension.AsksAtMost bound) (fewer : ∀ state batch ask below, (extension.part state batch ask below).QueryBound each) {distance : ℝ≥0∞} :
    let simulator := ServiceSimulator.extend (I := proofsOnly T.Mode Read Report) (laws.honest.simulator.showing read) extension
    ∀ provider (same : T.announcement provider = announced) weights,
    let secrets := provers.secrets provider weights
    let served : Service (T.interface announced) := same ▸ family.served provers claims other provider weights
    (served.showing post).world.Near (World.extend (I := proofsOnly T.Mode Read Report) ((laws.honest.service secrets).showing read).world extension) limits distance →
    simulator.AnswersConsistently (leak secrets) limits →
    ZeroKnowledgeBy simulator (served.showing post) (leak secrets) limits
      (hidingError bounds sizes (family.protocol laws.first).model.copies limits.batches (limits.queries + (1 + limits.batches) * bound + limits.parts * each) + distance) := by
  intro simulator provider same weights secrets served near consistent
  have extended := extensionHides (I := proofsOnly T.Mode Read Report) extension few fewer limits (showingHides read
    (Final.compilerHides laws.honest { limits with queries := limits.queries + (1 + limits.batches) * bound + limits.parts * each } hides form bitChecks secrets (valid _ _)))
  rw [sameMode] at extended
  exact nearServiceHides near extended consistent

end FlashProve.Compiler
