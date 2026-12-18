-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherHides.lean: general steps on zero knowledge: extensions, a service near a simulated world, and showing only a part of the published files.
Limits: nothing is said on the architecture or on programs. The simulators' time is not bounded.
-/
import Face.Final.FurtherCompilerHides
import Face.CompileHides
import FaceProof.ExtendedHides
import FaceProof.ExtendedCoreSteady
import FaceProof.DrawnServicePlain
import Face.AdaptiveVerdicts
import Face.Final.FurtherRounds
import FaceProof.RoundSplice
import FaceProof.LookAlike
import Quick.RunNoise8
import FaceProof.ScoredVerdicts
import Face.NamedSimulator
import FaceProof.GradingLift
import FaceProof.ScoreSoundKit
import HashCoreProof.Sh.PrintedSound

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

/-! ## 1. General steps -/

namespace VerifiableInference
variable {I J : Interface} {AtBatch AtPart AtBatch' AtPart' : Type} {error error' : ℝ≥0∞}

/-- **Extensions keep the distance**, with their queries counted as the adversary's. -/
theorem extensionHides {simulator : ServiceSimulator I AtBatch AtPart} {service : Service I} {leak} (extension : Extension I J)
    {bound each : ℕ} (few : extension.AsksAtMost bound) (fewer : ∀ state batch ask below, (extension.part state batch ask below).QueryBound each) (limits : Limits I.Mode)
    (hides : ZeroKnowledgeBy simulator service leak { limits with queries := limits.queries + (1 + limits.batches) * bound + limits.parts * each } error) :
    (service.world.extend extension).SimulatedBy (simulator.extend extension) (fun batch => leak ⟨extension.mode batch.mode, batch.members⟩)
      (limits.on extension.mode) error :=
  Extending.extensionHides extension few fewer limits hides

/-- **A service near a simulated world** is zero knowledge by the same simulator, if it answers consistently. -/
theorem nearServiceHides {simulator : ServiceSimulator I AtBatch AtPart} {service : Service I} {world leak} {limits : Limits I.Mode}
    (near : service.world.Near world limits error') (simulated : world.SimulatedBy simulator leak limits error)
    (consistent : simulator.AnswersConsistently leak limits) : ZeroKnowledgeBy simulator service leak limits (error + error') :=
  Extending.nearServiceHides near simulated consistent

/-- Zero knowledge stays if only a part of the published files is shown. -/
theorem showingHides {simulator : ServiceSimulator I AtBatch AtPart} {service : Service I} {leak limits} {Posted : Type} (posted : I.Published → Posted)
    (hides : ZeroKnowledgeBy simulator service leak limits error) : ZeroKnowledgeBy (simulator.showing posted) (service.showing posted) leak limits error :=
  hides.showing posted

end VerifiableInference
