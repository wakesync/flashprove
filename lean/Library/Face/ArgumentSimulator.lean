-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ArgumentSimulator.lean: the compiler's simulator (Face/CompilerHides) as a simulator of the primitive of Library/ZKCP/Definitions.
-/
import Face.CompilerHides
import Face.ProofServiceOneByOne

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

/-- For each instance it draws a slot, simulates a batch of this one request, told that it passes, and writes the client's file into the files of the batch. It repeats its first answer to a repeated query. -/
def Honest.argumentSimulator (honest : Honest protocol Secrets Tape Report) (asProof : ProofFiles → T.Proof) (mode : T.Mode) (seat : PMF ℕ) :
    CommitAndProve.Simulator 256 Unit Commitment (List Token × List Token) T.Proof :=
  ProofService.repeating
    { St := honest.simulator.State
      init _ proofs := (honest.simulator.start proofs).map fun started => (started.1, started.2.2)
      answer := honest.simulator.query
      prove state text := seat.bind fun slot => (honest.simulator.batch state mode [⟨0, text.1, text.2⟩] ([true], [slot])).map fun made =>
        (asProof ((made.2.1 0).2.elim ⟨[], [], [], [], fun _ => false, [], []⟩ fun client => { made.1.1 with client }), made.2.2) }

end FlashProve.Compiler
