-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompileModes.lean: the compiler for a protocol with modes, where each proof names its mode. -/
import Face.ChargedOnce
namespace KL
open VerifiableInference FlashProve FlashProve.Compiler
/-- One commitment for all modes. A proof is checked as the compiled protocol with links checks it at its mode. -/
noncomputable def compileAtAnyMode {Mode Weights Safeguard Verdict : Type} (modes : Modes Mode Weights Safeguard Verdict) (nextToken : Weights → List Token → Option Token)
    (sample : RandomizedOracleAlgorithm modes.model.Randomness) (prove : Weights → modes.model.Randomness → List Token → List Token → RandomizedOracleAlgorithm (Mode × modes.Proof × LinkFiles)) : ArgumentSystem :=
  let files weights randomness prompt output := (prove weights randomness prompt output).bind (.done ·.2)
  { modes.compileLinked (fun _ => none) nextToken sample files with
    Proof := Mode × modes.Proof × LinkFiles, prove
    verify commitment prompt output proof := (Compiler.compileLinked (modes.linked proof.1) nextToken sample files).verify commitment prompt output proof.2 }
end KL
