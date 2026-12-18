-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompileHides.lean: what the statement on zero knowledge of the compiler of Face/Compile needs beside the provers: the laws of their draws, what is told, and the simulator's secrets.
Limits: nothing here ties sample and tape to the seeded draws of Provers, or relation to the claims; only the premise on nearness does. That they make no query is Form.draws.
-/
import Face.Compile
import Face.CompilerHides

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}

/-- The fields of Honest that Provers lacks. -/
structure Hiding (provers : Provers family Secrets Tape) (Report : Type) where
  sample : RandomizedOracleAlgorithm T.Randomness
  tape : ∀ mode, RandomizedOracleAlgorithm (Tape mode)
  first : T.Mode
  relation : Secrets → T.Mode → List Token → List Token → Prop
  reports : Secrets → T.Mode → List ClientRequest → (ℕ → ℕ) → List Report
  verdictOf : Report → Option Verdict
  Valid : Secrets → Prop
  blank : Secrets
  masks : ∀ mode, (family.protocol mode).Outcome → ℕ → List Token → List Token → Option (Bytes × Bytes)
  verdictMasks : ∀ mode, (family.protocol mode).Outcome → ℕ → Option Verdict → Bytes

/-- The same committers, strategies and slots, under the laws given. -/
def Hiding.honest {provers : Provers family Secrets Tape} {Report : Type} (laws : Hiding provers Report) : Honest family.protocol Secrets Tape Report :=
  { laws with toStrategies := { provers.toStrategies with seededTape := laws.tape } }

/-- The service of the compiled system before it writes claims into the requests. -/
abbrev Protocols.served (family : Protocols T Safeguard Verdict) (provers : Provers family Secrets Tape) (claims : ServiceClaims T) (other : OtherFiles family Tape)
    (provider : T.Provider) (weights : T.Weights) : Service (T.interface (T.announcement provider)) :=
  provers.service (other.additions provider weights) other.writers (provers.secrets provider weights) (claims.relation · weights)

/-- The files as a client's verifier reads them, if they hold a proof on the weights; a receipt holds none. -/
def Protocols.read (family : Protocols T Safeguard Verdict) (files : ProofFiles) : Option ProofFiles :=
  if files.weights = [] then none else some (if family.offline.safeguard.isSome then files else { files with safeguardCommitment := fun _ => false, safeguardWeights := [], safeguardNames := [] })

/-- **The extension hands on the compiled files unchanged**: each client's proof, the file of the batch and the bit checks, where "file" and "bit check" read them. -/
def Protocols.HandedOn (family : Protocols T Safeguard Verdict) {Read Report Posted : Type} {announced : T.Announcement}
    (extension : Extension (proofsOnly T.Mode Read Report) { T.interface announced with Published := Posted })
    (file : T.Mode → T.BatchFile → Bytes) (bitCheck : T.Part → Option (ProofFiles × List Bytes)) : Prop :=
  ∀ mode, extension.Keeps ⟨fun shared own => own.2.bind fun client => family.read { shared.1 with client }, fun part => some ({ part.1 with client := [] }, part.2.1), (·.1.batch)⟩
    ⟨fun _ package => family.read ((family.protocol mode).files (family.proof mode (T.proof package))), bitCheck, file mode⟩

end FlashProve.Compiler
