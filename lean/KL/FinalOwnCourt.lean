-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnCourt.lean: statement 5 for kits under roots with judges, by one simulator for all providers on the same plans. -/
import KL.FinalOwnRing
import KL.GlueRide
noncomputable section
namespace KL
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open Compiler.Joint (Who who)
open scoped ENNReal Classical
namespace Final
namespace Court
variable (J : Court)
/-- Other providers of kits and judges on the same plans. -/
structure Other where
  kits : J.ring.Other
  judges : ∀ j, (J.provider j).Tables
/-- The same kits, roots and judges, run by them. -/
def runBy (other : J.Other) : Court := { J with ring := J.ring.runBy other.kits, provider j := (J.provider j).taking (other.judges j) }
end Court
end Final
end KL
