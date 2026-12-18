-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopCompileHides.lean: the provers of Face/IopCompile with what zero knowledge needs beside them, as the honest side of Face/IopHides and as that of the compiler.
-/
import Face.IopCompile
import Face.CompileHides

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop
open VerifiableInference Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}

/-- The laws of the random choices, what is told, and the simulator's secrets. -/
structure Hiding (provers : Provers family Secrets Tape) (Report : Type) where
  sample : PMF T.Randomness
  tape : ∀ mode, PMF (Tape mode)
  first : T.Mode
  relation : Secrets → T.Mode → List Token → List Token → Prop
  reports : Secrets → T.Mode → List ClientRequest → (ℕ → ℕ) → List Report
  verdictOf : Report → Option Verdict
  Valid : Secrets → Prop
  blank : Secrets
  masks : ∀ mode, (family.at mode).Outcome → ℕ → List Token → List Token → Option (Bytes × Bytes)
  verdictMasks : ∀ mode, (family.at mode).Outcome → ℕ → Option Verdict → Bytes

variable {provers : Provers family Secrets Tape} (laws : Hiding provers Report)

def Hiding.honest : Honest (T := T) family.at Secrets Tape Report :=
  { laws with
    committers := fun _ secrets drawn => ⟨(provers.committers secrets drawn).model, (provers.committers secrets drawn).safeguard⟩
    prover := provers.prover, slot := provers.slot }

/-- The compiled provers, at values that the programs of uniform draw by these laws; that they make no query is asked by Compiler.Honest.Small. -/
def Hiding.laidOut (layout : FamilyLayout T.Mode family.Name T.Proof) (draws : Draws T Tape) (uniform : laws.honest.Draws) :
    Compiler.Hiding (provers.laidOut family layout draws) Report :=
  { laws with sample := uniform.sample, tape := uniform.tape }

end FlashProve.Iop
