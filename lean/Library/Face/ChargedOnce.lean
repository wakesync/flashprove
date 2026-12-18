-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ChargedOnce.lean: protocols with several modes and links over one pair of commitments; the files in a proof, by kind; the game of many proofs with a bound on the unlike files of each kind; the error. Definitions only; statements and limits: Face/Final/CompilerChargesOnce.
-/
import Face.Final.FilesOnce
import Face.LinkedProtocol
import Face.RoundLink

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference

/-- SoundAdaptiveAtEachWith, the same experiment and the same event. Of each kind the prover hands at most so many unlike files, on every path, and ε also reads these bounds. -/
def SoundAdaptiveByKinds {Kind File : Type} (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (variants : List Token → List (List Token)) (file : Kind → List Token → system.Proof → Option File)
    (ε : ℕ → ℕ → (Kind → ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofCount : ℕ) (most : Kind → ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries →
    ∀ prover : State → AdaptiveProverEach system.Proof,
      (∀ state, (prover state).Bound proverQueries proofCount) → (∀ state kind, (prover state).HandsAtMost (file kind) (most kind) ∅) →
      Prob (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let checked ← system.interactEach variants commitment (prover state)
          pure (extractor commitment queryLog, checked))
        {(extracted, checked) |
          ∃ prompt output, (prompt, output, true) ∈ checked ∧ ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output}
        ≤ ε (committerQueries + proverQueries) proofCount most

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference

/-- The fields of a protocol that depend on the mode. -/
structure Batch (Name Proof Verdict : Type) where
  Outcome : Type
  files : Proof → ProofFiles
  configuration : Bytes
  label : String
  slots : ℕ
  prompts : PromptForm
  rounds : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds Name Outcome
  maskLength : Outcome → ℕ
  holds : Bool → Outcome → ℕ → Bytes → Option Bytes → List Token → List Token → Bool
  verdictMaskLength : ℕ
  verdict : Outcome → ℕ → Bytes → Option Verdict

/-- One pair of commitments with their links, and one proof of a batch for each mode. -/
structure Modes (Mode Weights Safeguard Verdict : Type) where
  (Name Proof : Type)
  [names : DecidableEq Name]
  randomString : List Bytes
  model : Committed Name Weights
  safeguard : Option (Committed Name Safeguard)
  (modelLink safeguardLink : LinkProof Name)
  batch : Mode → Batch Name Proof Verdict

attribute [instance] Modes.names

/-- The kinds of file that are charged. A sample is named by the safeguard's commitment; the model's commitment is one for the run. -/
inductive FileKind
  | offline | link | sample | safeguardOffline | safeguardLink | online
  deriving DecidableEq, Fintype

variable {Mode Weights Safeguard Verdict : Type} (modes : Modes Mode Weights Safeguard Verdict)

abbrev Modes.at (mode : Mode) : Protocol Weights Safeguard Verdict := { modes, modes.batch mode with }

abbrev Modes.linked (mode : Mode) : LinkedProtocol Weights Safeguard Verdict := ⟨modes.at mode, modes.modelLink, modes.safeguardLink⟩

/-- The prompt passes some test of a client at the mode. -/
def Modes.Passes (mode : Mode) (prompt : List Token) : Prop :=
  ∃ textOnly outcome slot masks replyMask output, (modes.batch mode).holds textOnly outcome slot masks replyMask prompt output

/-- **Round-by-round knowledge soundness for all modes, with links**: Protocol.RoundByRound and WithLinks with one set of good strings, one pair of relations and one pair of samples for all modes, and a proof of a batch for each.
No total is named; charge bounds the error of a sample and the sum of the errors of a file of each kind, at all options and modes. -/
structure Modes.RoundByRound (extract : Oracle → Option Weights) (extract' : Oracle → Option Safeguard) (goal : ∀ mode, (modes.at mode).Goal)
    (round string : ℝ≥0∞) (charge : FileKind → ℝ≥0∞) where
  Good : List Bytes → Prop
  Fixes : List Bytes → Bytes × Bytes → Oracle → Weights → Prop
  FixesSafeguard : List Bytes → Bytes × Bytes → Oracle → Option Safeguard → Prop
  (Separates SeparatesSafeguard : Oracle → Bytes → Prop)
  (modelErrors linkErrors safeguardErrors safeguardLinkErrors : Bytes → List ℝ≥0∞)
  batchErrors : Mode → Bytes → List ℝ≥0∞
  string : chance modes.randomString (¬ Good ·) ≤ string
  sample : modes.model.Samples Separates (charge .sample) ∧ ∀ part ∈ modes.safeguard, part.Samples SeparatesSafeguard (charge .sample)
  model : modes.model.LinkSound modes.modelLink round Good Separates modelErrors linkErrors
    fun string anchor data copy => ∃ weights ∈ extract anchor, Fixes string data copy weights
  safeguard : ∀ part ∈ modes.safeguard, part.LinkSound modes.safeguardLink round Good SeparatesSafeguard safeguardErrors safeguardLinkErrors
    fun string anchor data copy => FixesSafeguard string data copy (extract' anchor)
  batch : ∀ mode string, Good string → ∀ options data data' copy copy' (slots : ℕ → Sealed),
    modes.model.copy.2.Holds copy → (∀ part ∈ modes.safeguard, part.copy.2.Holds copy') →
    ((modes.batch mode).rounds string options data data').Enforces
      (fun outcome => ∀ weights found, Fixes string data copy weights → (modes.safeguard.isSome → FixesSafeguard string data' copy' found) →
        ∀ slot < (modes.batch mode).slots, goal mode weights found outcome slot (slots slot))
      ((modes.model.copy.1, copy) :: modes.safeguard.toList.map fun part => (part.copy.1, copy')) (batchErrors mode options)
  sums : ∀ options, (modelErrors options).sum ≤ charge .offline ∧ (linkErrors options).sum ≤ charge .link ∧ (safeguardErrors options).sum ≤ charge .safeguardOffline ∧
    (safeguardLinkErrors options).sum ≤ charge .safeguardLink ∧ ∀ mode, (batchErrors mode options).sum ≤ charge .online

variable {modes} in
/-- Protocol.RoundByRound.Regular for all modes, with the links' labels among the labels and the passing prompts as those to be parsed. New: unlike modes differ in label or configuration, so in the first input of a batch (apart), and in the hashed request of a slot the digest of the reply stands at one of at most so many places, found from the bytes alone (seals, in the place of masks: the options fix the length of the masks, no longer one of two). -/
structure Modes.RoundByRound.Regular {extract extract' goal round string charge} (sound : modes.RoundByRound extract extract' goal round string charge) (fields : ℕ) : Prop where
  model : modes.model.Regular round sound.modelErrors
  safeguard : ∀ part ∈ modes.safeguard, part.Regular round sound.safeguardErrors
  sample : charge .sample ≤ round
  batch : ∀ mode string options data data', ((modes.batch mode).rounds string options data data').Regular round (sound.batchErrors mode options) 0 0
  seals : ∃ find : Bytes → List ℕ, (∀ bytes, (find bytes).length ≤ fields) ∧ ∀ mode options, ∃ length,
    (∀ string data data' oracles, ((modes.batch mode).rounds string options data data').Enforces ((modes.batch mode).maskLength · = length) oracles []) ∧
    ∀ masks prompt rest, masks.length = length → modes.Passes mode prompt →
      length + ((modes.batch mode).prompts.head prompt).length ∈ find (masks ++ (modes.batch mode).prompts.head prompt ++ rest)
  words : ∀ mode, (modes.batch mode).prompts.Parses (modes.Passes mode) ∧ ∀ textOnly outcome slot masks replyMask prompt output,
    (modes.batch mode).holds textOnly outcome slot masks replyMask prompt output →
      ∀ word ∈ ((modes.batch mode).prompts.text prompt).length :: output.length :: (modes.batch mode).prompts.text prompt ++ output, word < 2 ^ 32
  label : ∀ mode, (modes.batch mode).label.length < 2 ^ 32 ∧ ∀ letter ∈ (modes.batch mode).label.toList, letter.toNat < 256
  labels : ∀ mode, ((modes.batch mode).label :: modes.model.label :: modes.model.sampleLabel :: modes.modelLink.label ::
    modes.safeguard.toList.flatMap fun part => [part.label, part.sampleLabel, modes.safeguardLink.label]).Nodup
  apart : ∀ mode other, (modes.batch mode).label = (modes.batch other).label → (modes.batch mode).configuration = (modes.batch other).configuration → mode = other
  pieces : ∀ piece ∈ modes.randomString, piece.length ≤ 62

variable {modes} in
/-- The model's one-time proof enforces by itself, at the same errors, that weights are extracted. That is fixed before its first coin, so this and the ties hold together at these errors. Asked only where one-time files are checked without a batch. -/
def Modes.RoundByRound.Finds {extract extract' goal round string charge} (sound : modes.RoundByRound extract extract' goal round string charge) : Prop :=
  ∀ string, sound.Good string → ∀ anchor point, modes.model.anchor.2.Holds anchor → point.length = 32 → sound.Separates anchor point →
    modes.model.EstablishesAt string sound.modelErrors (fun sampled => (extract sampled).isSome) (fun _ _ _ => True) anchor point

/-- **The file of each kind** that a check at a mode reads, given the links and the digests at which proofs are left out. A one-time file or a link counts with all its bytes, unless it is left out.
The file of a batch counts with its mode and with all that its first input hashes: both files of names, the heads of the one-time files or links in use, the safeguard's commitment. -/
def Modes.file (mode : Mode) (files : ProofFiles) (links : LinkFiles) (kept keptLinks : KeptDigests) : FileKind → Option (Option Mode × List Bytes)
  | .offline => if kept.1 = none then some (none, [files.weights]) else none
  | .link => if keptLinks.1 = none then links.1.map (none, [·]) else none
  | .sample => if modes.safeguard.isSome ∧ (kept.2 = none ∨ links.2.isSome ∧ keptLinks.2 = none) then some (none, [digestBytes files.safeguardCommitment]) else none
  | .safeguardOffline => if modes.safeguard.isSome ∧ kept.2 = none then some (none, [files.safeguardWeights]) else none
  | .safeguardLink => if modes.safeguard.isSome ∧ keptLinks.2 = none then links.2.map (none, [·]) else none
  | .online => some (some mode, files.batch :: files.names :: (links.1.getD files.weights).take (66 + modes.model.indexLength) :: modes.safeguard.toList.flatMap fun part =>
      [digestBytes files.safeguardCommitment, files.safeguardNames, (links.2.getD files.safeguardWeights).take (66 + part.indexLength)])

/-- How a prompt as sent names a mode and the prompt to check there. -/
abbrev ModeNaming (Mode : Type) : Type := List Token → Option (Mode × List Token)

variable (naming : ModeNaming Mode)

def Modes.verifyLinked (commitment : Commitment) (prompt output : List Token) (proof : modes.Proof × LinkFiles) : DeterministicOracleAlgorithm Bool :=
  (naming prompt).elim (.done false) fun named => do pure (← ((modes.linked named.1).check false commitment named.2 output proof).run).isSome

def Modes.compileLinked (nextToken : Weights → List Token → Option Token) (sample : RandomizedOracleAlgorithm modes.model.Randomness)
    (prove : Weights → modes.model.Randomness → List Token → List Token → RandomizedOracleAlgorithm (modes.Proof × LinkFiles)) : ArgumentSystem :=
  { Weights, PublicParameters := Unit, publicParameters _ := (), CommitmentRandomness := modes.model.Randomness, Proof := modes.Proof × LinkFiles, nextToken
    sampleCommitmentRandomness := sample, commit := modes.model.commit modes.randomString, prove, verify := modes.verifyLinked naming }

/-- At most so many variants of a prompt, each at the mode of the prompt. -/
def ModeNaming.Keeps (variants : List Token → List (List Token)) (most : ℕ) : Prop :=
  ∀ prompt, (variants prompt).length ≤ most ∧ ∀ variant ∈ variants prompt, (naming variant).map (·.1) = (naming prompt).map (·.1)

/-- The files of a proof at the mode that the prompt names, nothing left out. -/
def Modes.handed (kind : FileKind) (prompt : List Token) (proof : modes.Proof × LinkFiles) : Option (Option Mode × List Bytes) :=
  (naming prompt).bind fun named => modes.file named.1 ((modes.batch named.1).files proof.1) proof.2 (none, none) (none, none) kind

/-- The claim at the mode that the prompt names. -/
def ModeNaming.claim (claim : Mode → Weights → List Token → List Token → Prop) (weights : Weights) (prompt output : List Token) : Prop :=
  ∃ named ∈ naming prompt, claim named.1 weights named.2 output

/-- collisionError where an input names up to so many further digests, five at least. -/
def collisionErrorAt (fields n : ℕ) : ℝ≥0∞ := (max 5 fields + 11 : ℕ) * ((n + 1) * (n + 2) : ℕ) / 2 ^ 257

/-- **The error after q queries of the adversary and n checks of at most so many queries each, which read at most so many unlike files of each kind.** The model's sample is paid once. -/
def chargedOnceError (round string : ℝ≥0∞) (charge : FileKind → ℝ≥0∞) (fields checkQueries q n : ℕ) (most : FileKind → ℕ) : ℝ≥0∞ :=
  q * round + (charge .sample + ∑ kind, most kind * charge kind) + string + collisionErrorAt fields (q + n * checkQueries)

end FlashProve.Compiler
