-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopChargedOnce.lean: round-by-round knowledge soundness and a regular layout for a whole family of interactive oracle proofs: relation, batches and online proof for each mode, in the layout also files, configuration, label, head and text, all else once; the compiled systems at the mode that a prompt names. Definitions only; statements and limits: Face/Final/IopChargesOnce.
-/
import Face.ChargedOnce
import Face.IopCompileLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop
open VerifiableInference Compiler

/-- Errors, with those of the online proof given for each mode. -/
structure FamilyErrors (Mode : Type) where
  (string sample : ℝ≥0∞)
  (model safeguard : (linking second : Bool) → List ℝ≥0∞)
  online : Mode → (options : Bytes) → List ℝ≥0∞

variable {T : ServiceTypes} {Safeguard Verdict : Type} (family : Family T.Mode T.Weights Safeguard Verdict) (layout : FamilyLayout T.Mode family.Name T.Proof)

/-- **Protocol.RoundByRound for all modes at once**: one set of good strings and one pair of relations between copies and secrets; the online proof of each mode enforces its goal. -/
structure Family.RoundByRound (goal : ∀ mode, (family.at mode).Goal) (errors : FamilyErrors T.Mode) where
  Good : List Bytes → Prop
  Fixes : List Bytes → Bytes × Bytes → Oracle → T.Weights → Prop
  FixesSafeguard : List Bytes → Bytes × Bytes → Oracle → Option Safeguard → Prop
  string : chance (List.range family.stringLength) (¬ Good ·) ≤ errors.string
  sample : family.model.Samples errors.sample ∧ ∀ scheme ∈ family.safeguard, scheme.Samples errors.sample
  model : letI := family.names; ∀ string, Good string →
    family.model.Ties string errors.model fun decoded data copy => ∃ weights ∈ decoded, Fixes string data copy weights
  safeguard : letI := family.names; ∀ string, Good string → ∀ scheme ∈ family.safeguard,
    scheme.Ties string errors.safeguard fun decoded data copy => FixesSafeguard string data copy decoded
  online : letI := family.names; ∀ mode string, Good string → ∀ options data data' copy copy' (entries : ℕ → Compiler.Sealed),
    family.model.copy.2.Holds copy → (∀ scheme ∈ family.safeguard, scheme.copy.2.Holds copy') →
    ((family.batch mode).online string options data data').Enforces
      (fun outcome => ∀ weights found, Fixes string data copy weights → (family.safeguard.isSome → FixesSafeguard string data' copy' found) →
        ∀ slot < (family.batch mode).slots, goal mode weights found outcome slot (entries slot))
      ((family.model.copy.1, copy) :: family.safeguard.toList.map fun scheme => (scheme.copy.1, copy')) (errors.online mode options)

/-- The prompt passes some test of a client at the mode. -/
def Family.Passes (mode : T.Mode) (prompt : List Token) : Prop :=
  ∃ textOnly outcome slot masks replyMask output, (family.batch mode).holds textOnly outcome slot masks replyMask prompt output

/-- **Protocol.Regular and RegularLinks for all modes at once.** In the place of a total, charge bounds a sample and the sum of the credited errors of a file of each kind. Unlike modes differ in label or configuration (apart),
and in the hashed request of a slot the digest of the reply stands at one of at most so many places, found from the bytes alone (seals). -/
structure Family.Regular (errors : FamilyErrors T.Mode) (round string : ℝ≥0∞) (charge : FileKind → ℝ≥0∞) (fields : ℕ) : Prop where
  pieces : layout.randomString.length = family.stringLength ∧ layout.randomString.Nodup ∧ ∀ piece ∈ layout.randomString, piece.length ≤ 62
  model : family.model.Regular layout.model round errors.model
  safeguard : ∀ scheme ∈ family.safeguard, scheme.Regular layout.safeguard round errors.safeguard
  online : ∀ mode options, ((layout.batch mode).online options).Distinct ∧ ∀ string data data',
    (((family.batch mode).online string options data data').dress ((layout.batch mode).online options) 0 0 0).Regular round
      (((layout.batch mode).online options).credit (errors.online mode options)) 0 0
  string : errors.string ≤ string
  sample : errors.sample ≤ charge .sample ∧ charge .sample ≤ round
  sums : ∀ options, (layout.model.credit errors.model false options).sum ≤ charge .offline ∧ (layout.model.credit errors.model true options).sum ≤ charge .link ∧
    (layout.safeguard.credit errors.safeguard false options).sum ≤ charge .safeguardOffline ∧ (layout.safeguard.credit errors.safeguard true options).sum ≤ charge .safeguardLink ∧
    ∀ mode, (((layout.batch mode).online options).credit (errors.online mode options)).sum ≤ charge .online
  seals : letI := family.names; ∃ find : Bytes → List ℕ, (∀ bytes, (find bytes).length ≤ fields) ∧ ∀ mode options, ∃ length,
    (∀ string data data' oracles, ((family.batch mode).online string options data data').Enforces ((family.batch mode).maskLength · = length) oracles []) ∧
    ∀ masks prompt rest, masks.length = length → family.Passes mode prompt →
      length + ((layout.batch mode).head prompt).length ∈ find (masks ++ (layout.batch mode).head prompt ++ rest)
  words : ∀ mode, PromptForm.Parses ⟨(family.batch mode).fixed, (layout.batch mode).head, (layout.batch mode).text⟩ (family.Passes mode) ∧
    ∀ textOnly outcome slot masks replyMask prompt output, (family.batch mode).holds textOnly outcome slot masks replyMask prompt output →
      ∀ word ∈ ((layout.batch mode).text prompt).length :: output.length :: (layout.batch mode).text prompt ++ output, word < 2 ^ 32
  label : ∀ mode, (layout.batch mode).label.length < 2 ^ 32 ∧ ∀ letter ∈ (layout.batch mode).label.toList, letter.toNat < 256
  labels : ∀ mode, ((layout.batch mode).label :: layout.model.label :: layout.model.sampleLabel :: layout.model.linkLabel ::
    family.safeguard.toList.flatMap fun _ => [layout.safeguard.label, layout.safeguard.sampleLabel, layout.safeguard.linkLabel]).Nodup
  apart : ∀ mode other, (layout.batch mode).label = (layout.batch other).label → (layout.batch mode).configuration = (layout.batch other).configuration → mode = other

/-- The family in its layout; at each mode it is Family.linked. -/
abbrev Family.modes : Modes T.Mode T.Weights Safeguard Verdict :=
  { Name := family.Name, names := family.names, Proof := T.Proof, randomString := layout.randomString
    model := (family.model.dress layout.model).salted, safeguard := (family.safeguard.map (·.dress layout.safeguard)).map Committed.salted
    modelLink := ⟨layout.model.linkLabel, family.model.rounds layout.model true⟩
    safeguardLink := ⟨layout.safeguard.linkLabel, family.safeguard.elim (fun _ _ => .reject) (·.rounds layout.safeguard true)⟩
    batch := fun mode => { (family.at mode).laidOut (layout.at family mode) with } }

end FlashProve.Iop

namespace VerifiableInference
open FlashProve.Compiler

/-- A proof system at all modes at once: the prompt names the mode. It commits as the mode given does; where no mode is named the verifier says no. -/
def ProofSystem.atNamedMode (S : ProofSystem) (provider : S.Provider) (someMode : S.Mode) (naming : ModeNaming S.Mode) : ArgumentSystem :=
  { S.system provider someMode with
    nextToken weights prompt := (naming prompt).bind fun named => S.nextToken named.1 weights named.2
    prove weights randomness prompt output := let named := (naming prompt).getD (someMode, prompt); S.prove provider named.1 weights randomness named.2 output
    verify commitment prompt output proof := (naming prompt).elim (.done false) fun named => S.verify named.1 commitment named.2 output proof }

end VerifiableInference
