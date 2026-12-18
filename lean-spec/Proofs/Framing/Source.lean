-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKeyedSealedRooms
import Proofs.Prover.Sharp

/-! The implementation's provers under other names, with the page's table of salts. -/

noncomputable section
namespace Proofs.Framing
open KL KL.Klv KL.Final
variable {setup : Setup} (provider : Provider setup) (bytes : Seal)

abbrev namedProvers := provider.taggedUnder bytes provider.tables (2 ^ 26)
abbrev namedRenewals := provider.renewingUnder bytes provider.tables (2 ^ 26)

theorem vouched_named (y) : (setup.kernel.named y).Vouched (1 / 2 ^ 128) perCheck := (Final.Proof.checked setup.accepted).1.renamed ..

end Proofs.Framing
