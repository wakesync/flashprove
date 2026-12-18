-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.Code.FlashProveSpecReader
import Statements.Code.JudgePrograms
import Statements.JudgeRelation
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Proofs that certify a judge bit.** A proof under any parameters (`AnyProof`) _certifies_ a bit for a token sequence under digests $D$ and $D'$ if the sequence has at least two tokens, the proof names $D'$, and the following holds.
If the judge model of the proof's model class can't read the sequence (`SpecOnTensors.Takes`), then the bit is $1$, the domain separators pass (`SeparatedParameters.separatorsPass`), and its proof-string tuple passes the check of published proof strings under $D$ and $D'$ (`HolographicProtocol.checkPublished`).
Otherwise the proof is accepted under $D$ (`AnyProof.accepted`), its request is the judge request for the sequence and some safeguard bits (`SpecOnTensors.judgeRequest`), and the bit is the lowest of these. -/
def AnyProof.showsBit (π : AnyProof T) (D D' : Commitment)
    (text : List Token) (bit : Bool) : DeterministicAlgorithm Bool := do
  let ⟨pp, r, (_, _, strings), _⟩ := π
  unless 2 ≤ text.length ∧ strings.safeguardCommitment = D' do
    return false
  if ¬ pp.onTensors.Takes text then
    pure (bit && (← pp.separatorsPass) &&
      (← pp.iop.checkPublished (D, D') strings))
  else
    pure ((← π.accepted D) && r = pp.onTensors.judgeRequest text r.bits &&
      bit = r.bits.testBit 0)

end Statements
