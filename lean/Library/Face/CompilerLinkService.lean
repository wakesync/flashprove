-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerLinkService.lean: the verifiers and provers of links for the compiler's service, and the protocols and provers after a link.
Limits: both commitments are linked at once, from the anchors; the writers are those of the service without links.
-/
import Face.CompilerService
import Face.LinkedProtocol
import Face.ServiceLives

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict : Type} (protocol : T.Mode → Protocol T.Weights Safeguard Verdict)

/-- The verifiers of links, the draw of a link's randomness, the provers of the link with a given number, and the provers of the batches after it. -/
structure LinkStrategies (Secrets : Type) (Tape : T.Mode → Type) where
  links : ∀ mode, (protocol mode).Links
  Fresh : Type
  draw : RandomizedOracleAlgorithm Fresh
  provers : ∀ mode, Secrets → T.Randomness → ℕ → Fresh → LinkProver (protocol mode).Name × LinkProver (protocol mode).Name
  strategy : ∀ mode, Secrets → T.Randomness → Fresh → Tape mode → List (List Token × List Token) → (protocol mode).Prover

variable {protocol} {Secrets : Type} {Tape : T.Mode → Type} (side : Strategies protocol Secrets Tape) (later : LinkStrategies protocol Secrets Tape)

/-- The protocols with links in the place of both one-time proofs. -/
abbrev LinkStrategies.after (mode : T.Mode) : Protocol T.Weights Safeguard Verdict := (protocol mode).via (later.links mode) (true, true)

/-- The provers after a link. -/
def Strategies.afterLink (number : ℕ) (fresh : later.Fresh) : Strategies later.after Secrets Tape :=
  let linked mode : LinkedProtocol T.Weights Safeguard Verdict := ⟨protocol mode, later.links mode⟩
  let provers mode secrets randomness := (later.provers mode secrets randomness number fresh).map some some
  { side with
    committers mode secrets randomness := (linked mode).committersAfter (side.committers mode secrets randomness) (provers mode secrets randomness)
    strategy mode secrets randomness tape requests :=
      (linked mode).proverAfter (provers mode secrets randomness) (later.strategy mode secrets randomness fresh tape requests) }

/-- The same, with the randomness of the link beside that of the commitments. -/
def Strategies.atLink (number : ℕ) : Strategies (T := { T with Randomness := T.Randomness × later.Fresh }) later.after Secrets Tape :=
  { side with
    committers mode secrets both := (side.afterLink later number both.2).committers mode secrets both.1
    strategy mode secrets both := (side.afterLink later number both.2).strategy mode secrets both.1 }

variable {announced : T.Announcement} (additions : Additions T announced Tape) (laterAdditions : ℕ → Additions { T with Randomness := T.Randomness × later.Fresh } announced Tape)
  (writers : Writers T) (secrets : Secrets) (relation : T.Mode → List Token → List Token → Prop) (first : T.Mode)

/-- Files that hold links in the place of the weights files, as the checks with links take them beside the two weights files of the setup. -/
def besideSetup (setup : Bytes × Bytes) (files : ProofFiles) : ProofFiles × LinkFiles :=
  if files.weights.head? = some 1 then ({ files with weights := setup.1, safeguardWeights := setup.2 }, some files.weights, some files.safeguardWeights)
  else (files, none, none)

end FlashProve.Compiler
