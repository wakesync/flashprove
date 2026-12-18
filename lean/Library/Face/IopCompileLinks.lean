-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopCompileLinks.lean: the compiled system and bit check at a mode, with verifiers that also take links.
Limit: the honest prover here makes no link.
-/
import Face.IopCompile

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop
open VerifiableInference Compiler
variable {T : ServiceTypes} {Safeguard Verdict : Type} (family : Family T.Mode T.Weights Safeguard Verdict) (layout : FamilyLayout T.Mode family.Name T.Proof)
  (mode : T.Mode)

abbrev Family.linked : LinkedProtocol T.Weights Safeguard Verdict := (family.at mode).laidOutWithLinks (layout.at family mode)

def Family.verifyWithLinks (commitment : Commitment) (prompt output : List Token) (proof : T.Proof × LinkFiles) : DeterministicOracleAlgorithm Bool := do
  pure (← ((family.linked layout mode).check false commitment prompt output proof).run).isSome

abbrev Family.bitCheckWithLinks (textOnly : Bool) : BitCheck := compileBitCheckLinked (family.linked layout mode) textOnly

/-- The system with a verifier that takes links beside a proof. -/
abbrev withLinks (system : ArgumentSystem)
    (verify : Commitment → List Token → List Token → system.Proof × LinkFiles → DeterministicOracleAlgorithm Bool) : ArgumentSystem :=
  { system with
    Proof := system.Proof × LinkFiles
    prove := fun weights randomness prompt output => (system.prove weights randomness prompt output).bind fun proof => .done (proof, none, none)
    verify }

end FlashProve.Iop
