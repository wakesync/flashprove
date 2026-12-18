-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveInterpreter
import Statements.Code.FlashProvePartialCheck
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The extended translator of FlashProve.** These are the honest provers (`Tables.provers`) of the prover description with the common tape (`withCommonTape`), and of tables that are witnesses (`Tables.AreWitnesses`) for the secrets and the admitted batches, which in a restricted length variant have to be provable. -/
def flashProveExtendedTranslator [KL.Final.Intake] :
    ExtendedTranslator flashProveTranslator where
  provers description := fun data isPartial secrets Fits =>
    {H | ∃ V ∈ (chosen fun V : ParsedVerifierDescription =>
        V.last = description.last ∧
        ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i))),
      ∃ (own : Set V.iop.Secrets) (Fits' : V.iop.Provability)
        (tables : Tables V) (alone scoresToTry : _),
        let programs (i : Fin (V.last + 1)) :=
          withCommonTape (data.programs i)
        secrets ≍ own ∧ Fits ≍ Fits' ∧
        H ≍ tables.provers programs alone scoresToTry ∧
        ∀ x ∈ own, tables.AreWitnesses programs x fun p texts =>
          V.iop.Admitted p (withoutScores texts) ∧
          (isPartial p.1 → ∃ requests, Fits' x p requests ∧
            texts = requests.map fun r => (r.score :: r.prompt, r.output))}

end Statements
