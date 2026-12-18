-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/BareCompiledError.lean: for the hashed protocol with no credit for proofs of work, the sort of queries that pay the first term of its error, and the programs with every test of work granted. Definitions.
-/
import Face.RoundCalls

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve
open VerifiableInference

/-- **An input that moves a state**: a step of a transcript (use 2), or any other input of odd length whose last byte is 2 or 130. The test of a proof of work (use 44) is none; the step that takes the work's number into the state is one. -/
def Compiler.MovesState : BitString → Prop := Compiler.EndsInUse [2]

open Classical in
/-- **The program with every test of work granted**: a query at the use 44 (the test of a proof of work) is not asked, and the program goes on with the digest 0, at which every test passes. All other queries stay. -/
def Compiler.granting {α : Type} : DeterministicOracleAlgorithm α → DeterministicOracleAlgorithm α
  | .done result => .done result
  | .query input next => if Compiler.EndsInUse [44] input then granting (next fun _ => false) else .query input fun answer => granting (next answer)

/-- The system whose verifier grants every test of work. It reads the same files. -/
def Compiler.grantingWork (system : ArgumentSystem) : ArgumentSystem :=
  { system with verify := fun commitment prompt output proof => Compiler.granting (system.verify commitment prompt output proof) }

/-- The bit check whose client's check and reading grant every test of work. -/
def Compiler.bitCheckGrantingWork {Announced : Type} (bitCheck : BitCheck Announced) : BitCheck Announced :=
  { bitCheck with
    check := fun commitments prompt output files => Compiler.granting (bitCheck.check commitments prompt output files)
    read := fun commitments shared evidence => Compiler.granting (bitCheck.read commitments shared evidence) }

end FlashProve
