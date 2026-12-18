-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Face.ChargedOnce
import KL.PathsOnce
import Proofs.Base.Algorithms
import Proofs.Base.Openings

/-! What it is for the page's protocols to match the implementation's. Matching protocols are compiled
to algorithms that agree at every hash function: see `Proofs.Compiler.Agree`. -/

noncomputable section
namespace Statements
open FlashProve
variable {α β Secret Secret' W G : Type}

/-- The result of a check at a hash function. -/
def Check.at (h : Hash) (c : Check α) : Option α := DeterministicAlgorithm.evaluate h (OptionT.run c)

/-- The result of a reading at a hash function, with the rest of the file. -/
def Reading.at (h : Hash) (r : Reading α) (file : Bytes) : Option (α × Bytes) := Check.at h (StateT.run r file)

def LeafRule.toSrc : LeafRule → Compiler.LeafRule
  | .salted tree => .salted tree false
  | .whole _ => .whole
  | .parts count => .parts count

def LeafRule.fours : LeafRule → Bool
  | .whole fours => fours
  | _ => false

def OracleFormat.toShape (format : OracleFormat) : Compiler.TreeShape :=
  ⟨format.symbols, format.symbolLength, format.rule.toSrc, format.rule.fours⟩

def Transcript.toSrc (t : Transcript) : Compiler.Transcript := ⟨t.state, 0, t.pending⟩

/-- A verifier as the implementation's rounds, with `out` applied to its result. -/
def Verifier.toRounds (out : α → β) : Verifier α → Compiler.Rounds ℕ β
  | .accept result => .accept (out result)
  | .reject => .reject
  | .message length next => .message length fun m => (next m).toRounds out
  | .oracle name format next => .oracle name format.toShape (next.toRounds out)
  | .toss work count next =>
    if work = 0 then .draw ((List.range count).map .place) fun coins => (next coins).toRounds out
    else .work work (.draw ((List.range count).map .place) fun coins => (next coins).toRounds out)
  | .query name places next => .query [name] places false fun found => (next (found.headD [])).toRounds out

/-- The verifier never queries the oracle of this name. -/
def Verifier.Avoids (name : ℕ) : Verifier α → Prop
  | .accept _ | .reject => True
  | .message _ next => ∀ m, (next m).Avoids name
  | .toss _ _ next => ∀ coins, (next coins).Avoids name
  | .oracle _ _ next => next.Avoids name
  | .query own _ next => own ≠ name ∧ ∀ found, (next found).Avoids name

/-- An offline or link proof as the implementation's rounds, which open the seal first. -/
def Encoding.rounds (S : Encoding Secret) (linking : Bool) (string : List Bytes) (options : Bytes) :
    Compiler.Rounds ℕ Bytes :=
  .query [0] [0] false fun found =>
    ((if linking then S.link else S.offline) (Iop.isSecond options) string
      ((found.flatten.flatten.drop 32).take 32) (found.flatten.flatten.drop 64) []).toRounds id

/-- The encoding at a key, but for the root of its index. -/
abbrev Encoding.under (S : Encoding Secret) (key : IndexKey) : Encoding Secret :=
  { S with
    index := none, proofLabel := S.proofLabel ++ key.tagBytes
    offline second string point answer _ := S.offline second string point answer key.sample
    link second string point answer _ := S.link second string point answer (key.sample.take 32) }

/-- What commitments and heads use of an encoding. -/
structure Encoding.Shaped (S : Encoding Secret) (ofSafeguard : Bool) (part : Compiler.Committed ℕ Secret') : Prop where
  frame : part.frame = S.label := by rfl
  publicFiles : part.publicFiles = [] := by rfl
  label : part.label = (roleTags ofSafeguard).commit := by rfl
  anchor : part.anchor = (1, S.word.toShape) := by rfl
  copy : part.copy = (bif ofSafeguard then 8 else 1, S.copy.toShape) := by rfl
  copies : part.copies = 1 := by rfl
  indexLength : part.indexLength = 32 + S.answerLength := by rfl
  valuesLength : part.valuesLength = 0 := by rfl
  sampleLabel : part.sampleLabel = (roleTags ofSafeguard).sample := by rfl
  sampleFrame : part.sampleFrame = S.label := by rfl
  sealName : part.sealName = 0 := by rfl
  sealTree : part.sealTree = 0 := by rfl
  answerLength : part.answerLength = S.answerLength := by rfl
  linked : part.linked = fun _ _ _ => true := by rfl

/-- All that the verifier uses of an encoding without an index. The secrets play no part. -/
structure Encoding.Matches (S : Encoding Secret) (ofSafeguard : Bool) (part : Compiler.Committed ℕ Secret') : Prop extends S.Shaped ofSafeguard part where
  noIndex : S.index = none := by rfl
  configuration : part.configuration = S.proofLabel ++ S.label := by rfl
  rounds : ∀ string options, part.rounds string options =
    if options.getD 0 0 = 0 then S.rounds false string options else .reject
  avoids : ∀ second string point answer, (S.offline second string point answer []).Avoids 0

structure Encoding.LinkMatches (S : Encoding Secret) (ofSafeguard : Bool) (link : Compiler.LinkProof ℕ) : Prop where
  label : link.label = (roleTags ofSafeguard).link := by rfl
  rounds : ∀ string options, link.rounds string options = S.rounds true string options
  avoids : ∀ second string point answer, (S.link second string point answer []).Avoids 0

/-- An encoding under a commit key against a commitment of the implementation under its key, if it has one. -/
def Encoding.Keyed (S : Encoding Secret) (g : Bool) (part : Compiler.Committed ℕ Secret') (link : Compiler.LinkProof ℕ) (key : IndexKey) :
    Option (KL.Paths.Once ℕ) → Prop
  | none => S.Matches g part ∧ S.LinkMatches g link ∧ key = {}
  | some K => (∃ I ∈ S.index, K.name = indexOracle ∧ K.shape = I.format.toShape ∧ K.root = key.root) ∧
      (S.under key).Matches g (K.keyed part) ∧ (S.under key).LinkMatches g ⟨link.label, K.link⟩

theorem Encoding.Keyed.shaped {S : Encoding Secret} {g} {part : Compiler.Committed ℕ Secret'} {link key K} (k : S.Keyed g part link key K) : S.Shaped g part := by
  cases K with
  | none => exact k.1.toShaped
  | some K => have m := k.2.1; exact ⟨m.frame, m.publicFiles, m.label, m.anchor, m.copy, m.copies, m.indexLength, m.valuesLength, m.sampleLabel, m.sampleFrame, m.sealName, m.sealTree, m.answerLength, m.linked⟩

instance {S : Encoding Secret} {g} {part : Compiler.Committed ℕ Secret'} : Coe (S.Matches g part) (S.Shaped g part) := ⟨(·.toShaped)⟩

/-- At this string, a secret and randomness of the page give the same leaves and answers as those of the implementation. -/
structure Encoding.Encodes (S : Encoding Secret) (part : Compiler.Committed ℕ Secret') (string : List Bytes)
    (secret : Secret) (randomness : S.EncodingRandomness × Salts) (secret' : Secret') (randomness' : part.Randomness) : Prop where
  leaf : ∀ place < S.word.symbols, part.leaf string secret' randomness' place =
    (randomness.2 (0, 0, place), S.encode string secret randomness.1 place)
  answer : ∀ point : Bytes, point.length = 32 → part.answer string secret' randomness' point =
    (randomness.2 (0, 1, 0), S.honestOutOfDomainAnswer string secret randomness.1 point)

/-- The online part at one placement without an index. `out` turns the page's outcomes into the implementation's. -/
structure HolographicProtocol.BatchMatches (P : HolographicProtocol) (p : P.BatchLayout)
    (batch : Compiler.Batch ℕ Compiler.ProofFiles ℕ) (out : Bool → P.BatchResult → batch.Outcome) : Prop where
  files : batch.files = id := by rfl
  noIndex : P.index p = none := by rfl
  configuration : batch.configuration = P.batchHeader p {} := by rfl
  label : batch.label = "batch" := by rfl
  slots : batch.slots = P.maxBatchSize p := by rfl
  head : batch.prompts.head = fun _ => [] := by rfl
  text : batch.prompts.text = List.tail := by rfl
  maskLength : batch.maskLength = fun _ => P.maskLength p := by rfl
  verdictMaskLength : batch.verdictMaskLength = P.maskLength p := by rfl
  rounds : ∀ string options data data', batch.rounds string options data data' =
    (P.onlineBatch p (Iop.isSecond options) string data.1 data'.1 []).toRounds (out (Iop.isSecond options))
  holds : ∀ second outcome, ∀ slot < P.maxBatchSize p, ∀ mask reply prompt output,
    batch.holds false (out second outcome) slot mask reply prompt output = true ↔
      P.acceptsSlot p second outcome slot mask prompt output
  verdict : ∀ second outcome, ∀ slot < P.maxBatchSize p, ∀ mask,
    batch.verdict (out second outcome) slot mask = P.readBits p second outcome slot mask

/-- A linked protocol of the implementation, from its parts. `modes.linked mode` has this form by `rfl`. -/
abbrev Src.assembled (randomString : List Bytes) (model : Compiler.Committed ℕ W) (guard : Compiler.Committed ℕ G)
    (link link' : Compiler.LinkProof ℕ) (batch : Compiler.Batch ℕ Compiler.ProofFiles ℕ) : Compiler.LinkedProtocol W G ℕ :=
  Compiler.Modes.linked (Mode := Unit)
    { Name := ℕ, Proof := Compiler.ProofFiles, randomString, model, safeguard := some guard,
      modelLink := link, safeguardLink := link', batch := fun _ => batch } ()

/-- A protocol of the page, at one placement, matches a linked protocol of the implementation. -/
inductive HolographicProtocol.Matches (P : HolographicProtocol) (p : P.BatchLayout) (Q : Compiler.LinkedProtocol W G ℕ) : Prop
  | mk (randomString : List Bytes) (model : Compiler.Committed ℕ W) (guard : Compiler.Committed ℕ G)
    (link link' : Compiler.LinkProof ℕ) (batch : Compiler.Batch ℕ Compiler.ProofFiles ℕ) (out : Bool → P.BatchResult → batch.Outcome)
    (parts : Q = Src.assembled randomString model guard link link' batch)
    (string : randomString = P.randomString)
    (weights : P.weights.Matches false model) (weightsLink : P.weights.LinkMatches false link)
    (safeguard : P.safeguard.Matches true guard) (safeguardLink : P.safeguard.LinkMatches true link')
    (online : P.BatchMatches p batch out)

end Statements
