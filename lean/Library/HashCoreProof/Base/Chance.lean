-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Base/Chance.lean: the number of bit vectors of a given length.
-/
import HashCoreProof.Base.Field
import Plain.KSumLaw
import HashCore.Cells
import VerifiableInference.RandomOracleModel
namespace HashCore
open Finset VerifiableInference
open scoped ENNReal

instance instFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm
theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]

end HashCore
