-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.RequestEq
import Proofs.Hash.Blake

namespace Proofs.Hash

theorem sameBlake : Check.SameBlake := blake2b_eq
theorem noiseAt_eq : Statements.noiseAt = KL.Ends.noiseAt := Check.noise_eq sameBlake

end Proofs.Hash
