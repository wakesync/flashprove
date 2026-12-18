-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopCompile.lean: the compiler on a family of interactive oracle proofs with a layout. The family has one pair of commitments and one online proof for each mode.
Limits: those of Face/Compile. The salts are a function of the drawn values, which the provers read too.
-/
import Face.IopLayoutProver
import Face.Compile
import Face.TreeExtractor

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop
open VerifiableInference Compiler

/-- The fields of a protocol that depend on the mode. -/
structure Online (Name Verdict : Type) where
  Outcome : Type
  slots : ℕ
  fixed : List Token → List Token
  online : List Bytes → (options : Bytes) → Bytes × Bytes → Bytes × Bytes → Verifier Name Outcome
  maskLength : Outcome → ℕ
  holds : Bool → Outcome → ℕ → Bytes → Option Bytes → List Token → List Token → Bool
  verdictMaskLength : ℕ
  verdict : Outcome → ℕ → Bytes → Option Verdict

structure Family (Mode Weights Safeguard Verdict : Type) where
  Name : Type
  [names : DecidableEq Name]
  stringLength : ℕ
  model : Scheme Name Weights
  safeguard : Option (Scheme Name Safeguard)
  batch : Mode → Online Name Verdict

structure OnlineLayout (Proof : Type) where
  files : Proof → ProofFiles
  configuration : Bytes
  label : String
  head : List Token → Bytes
  text : List Token → List Token
  online : (options : Bytes) → Layout

structure FamilyLayout (Mode Name Proof : Type) where
  randomString : List Bytes
  (model safeguard : SchemeLayout Name)
  batch : Mode → OnlineLayout Proof

variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} (family : Family T.Mode T.Weights Safeguard Verdict)
  (layout : FamilyLayout T.Mode family.Name T.Proof)

abbrev Family.with (batch : Online family.Name Verdict) : Protocol T.Weights Safeguard Verdict := { family, batch with }
abbrev Family.at (mode : T.Mode) := family.with (family.batch mode)
abbrev FamilyLayout.with (batch : OnlineLayout T.Proof) : ProtocolLayout family.Name := { layout, batch with Proof := T.Proof }
abbrev FamilyLayout.at (mode : T.Mode) := layout.with family (layout.batch mode)

/-- The protocol without an online proof. -/
abbrev Family.offline := family.with ⟨Unit, 0, id, fun _ _ _ _ => .reject, fun _ => 0, fun _ _ _ _ _ _ _ => false, 0, fun _ _ _ => none⟩

/-- The honest provers. They cannot query the hash function. They write no salt, but they read the drawn values, of which Draws makes the salts. -/
structure Provers (Secrets : Type) (Tape : T.Mode → Type) where
  secrets : T.Provider → T.Weights → Secrets
  randomness : T.Randomness → family.model.Randomness
  committers : Secrets → T.Randomness → family.offline.Committers
  holds : ∀ provider weights drawn, let held := (committers (secrets provider weights) drawn).model
    held.secret = weights ∧ held.randomness = randomness drawn
  prover : ∀ mode, Secrets → T.Randomness → Tape mode → List (List Token × List Token) → (family.at mode).Prover
  slot : ∀ {mode}, Tape mode → ℕ → ℕ

abbrev FullSalts (first : ℕ) : Type := {salts : Salts // salts.Full first}

/-- The programs that draw the random choices, and the tables of salts as functions of what they draw. Nothing here says that salts are uniform, fresh or
independent of the other choices; only a statement on zero knowledge of the service excludes what that would leak. -/
structure Draws (T : ServiceTypes) (Tape : T.Mode → Type) where
  sample : RandomizedOracleAlgorithm T.Randomness
  tape : ∀ mode, RandomizedOracleAlgorithm (Tape mode)
  salts : T.Randomness → FullSalts 32
  batchSalts : ∀ mode, Tape mode → FullSalts 40
  seeded : sample.AsksOnly (HasUse [14]) ∧ ∀ mode, (tape mode).AsksOnly (HasUse [14])

variable (provers : Provers family Secrets Tape) (draws : Draws T Tape)

abbrev offlineLayout := layout.with family ⟨(fun _ => ⟨[], [], [], [], fun _ => false, [], []⟩), [], "", fun _ => [], id, fun _ => ⟨fun _ => (.whole, false), fun _ => 0, fun _ => none, fun _ => false⟩⟩

abbrev laidOut : Protocols T Safeguard Verdict :=
  ⟨fun mode => (family.at mode).laidOut (layout.at family mode), (family.offline.laidOut (offlineLayout family layout)).commitments, fun _ => rfl,
    fun drawn => (provers.randomness drawn, draws.salts drawn), fun _ proof => proof⟩

def Provers.laidOut : Compiler.Provers (Iop.laidOut family layout provers draws) Secrets Tape where
  committers mode secrets drawn := let held := provers.committers secrets drawn
    (Protocol.Committers.dress (iop := family.at mode) (layout.at family mode) ⟨held.model, held.safeguard⟩).salted (draws.salts drawn)
  strategy mode secrets drawn tape requests := ((provers.prover mode secrets drawn tape requests).dress (layout.at family mode)).salted (draws.batchSalts mode tape)
  slot := provers.slot
  seededTape := draws.tape
  secrets := provers.secrets
  offline secrets drawn := 
    let held := (Protocol.Committers.dress (iop := family.offline) (offlineLayout family layout) (provers.committers secrets drawn)).salted (draws.salts drawn)
    ⟨held.model, held.safeguard⟩
  shared _ _ _ := HEq.rfl
  holds provider weights drawn := (provers.holds provider weights drawn).imp_right (congrArg (·, (draws.salts drawn).val))
  sample := draws.sample
  seeded := draws.seeded

variable (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape)

/-- **The compiler.** -/
abbrev compile : ProofService := (laidOut family layout provers draws).compile (provers.laidOut family layout draws) nextToken claims other

/-- **The same service with its bit check.** The second commitment opens with the randomness of the proof system and a table of salts. -/
abbrev compileBitChecked (bitChecking : BitChecking (provers.laidOut family layout draws) other) : BitCheckedProofService :=
  let scheme := family.safeguard.get (Option.isSome_map.symm.trans (Option.isSome_map.symm.trans bitChecking.hasSafeguard))
  { (laidOut family layout provers draws).compileBitChecked (provers.laidOut family layout draws) nextToken claims other bitChecking with
    SafeguardRandomness := fun _ => scheme.Randomness × FullSalts 32
    commitSafeguard := fun _ secret drawn => (scheme.dress layout.safeguard).salted.commit layout.randomString secret (drawn.1, drawn.2) }

/-- The tree extractors with the decoders of the proof system. -/
def Family.extractor : Commitment → QueryLog → Option T.Weights := (family.model.dress layout.model).salted.extractor family.model.extract

def Family.safeguardExtractor (commitment : Commitment) (log : QueryLog) : Option Safeguard :=
  family.safeguard.bind fun scheme => (scheme.dress layout.safeguard).salted.extractor scheme.extract commitment log

end FlashProve.Iop
