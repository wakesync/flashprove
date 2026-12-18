-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Programs
import Statements.Surface.Code.Boxes
import Statements.Code.RustBox
set_option autoImplicit false
namespace Statements.Surface

/-- The black box of the Rust verifier. -/
def rustVerifier (files : AuxiliaryFiles) (n : ProtocolName) : RustVerifier :=
  let R := Statements.rustVerifier files
  ⟨fun i keys layout C C' π => R.batch n.old i keys layout C ⟨π.weights, π.safeguard, C', π.batch, []⟩, fun i keys role => R.commit n.old i keys role.flag,
    fun keys C C₀ r π part => R.sameWeights n.old keys C C₀ r ⟨π.weights, π.safeguard, C₀, π.batch, part.1⟩ part.2⟩

end Statements.Surface
