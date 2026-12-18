-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PathsForm
import KL.PathsRecast
import Proofs.Compiler.Defs
import Proofs.Earlier.Honest

/-! The protocol whose verifier holds the index, and what ties a protocol to a sealing of the implementation. -/

noncomputable section
namespace Statements
open FlashProve
variable {α Mode W G : Type}

/-- The verifier reads the word in the place of each query to it. -/
def Verifier.inline (name : ℕ) (word : ℕ → Bytes) : Verifier α → Verifier α
  | .accept result => .accept result
  | .reject => .reject
  | .message length next => .message length fun m => (next m).inline name word
  | .oracle own format next => .oracle own format (next.inline name word)
  | .toss work count next => .toss work count fun c => (next c).inline name word
  | .query own places next =>
    if own = name then (next (places.map word)).inline name word else .query own places fun found => (next found).inline name word

/-- The implementation's tag of a key. -/
def IndexKey.tag (key : IndexKey) : KL.Tag := ⟨(key.identifier ++ key.sample.take 32).takeD 64 0, List.takeD_length ..⟩

/-- The key of a tag and a seal. -/
def IndexKey.of (own : KL.Tag × Bytes) : IndexKey := ⟨own.1.1.take 32, own.2⟩

variable (P : HolographicProtocol)

/-- The point in a tag, with the indexer's answer. -/
def HolographicProtocol.trueSample (m : P.BatchLayout × KL.Tag) (string : List Bytes) : Bytes :=
  m.2.1.drop 32 ++ (P.index m.1).elim [] (·.answer string (m.2.1.drop 32))

def HolographicProtocol.trueWord (p : P.BatchLayout) (string : List Bytes) : ℕ → Bytes := (P.index p).elim (fun _ => []) (·.word string)

@[reducible] def HolographicProtocol.held : HolographicProtocol :=
  { P with
    BatchLayout := P.BatchLayout × KL.Tag
    maxBatchSize m := P.maxBatchSize m.1
    describe m := ((P.describe m.1).1 ++ m.2.1, (P.describe m.1).2)
    Admitted m := P.Admitted m.1
    Allows m := P.Allows m.1
    bits m := P.bits m.1
    bitsAt m := P.bitsAt m.1
    indices := []
    indexOf _ := 0
    onlineBatch m second string sample sample' _ :=
      (P.onlineBatch m.1 second string sample sample' (P.trueSample m string)).inline indexOracle (P.trueWord m.1 string)
    maskLength m := P.maskLength m.1
    acceptsSlot m := P.acceptsSlot m.1
    readBits m := P.readBits m.1 }

variable {P}
def OnlineProver.held (online : OnlineProver) (m : P.BatchLayout × KL.Tag) : OnlineProver :=
  ⟨fun _ => online.masks (m.2.1.drop 32), fun second string sample sample' _ => online.prover second string sample sample' (m.2.1.drop 32)⟩

@[reducible] def HonestProvers.held (H : HonestProvers P) : HonestProvers P.held :=
  { H with
    sampleBatchTape m := H.sampleBatchTape m.1
    onlineProver m secrets ρ ρ' τ texts := (H.onlineProver m.1 secrets ρ ρ' τ texts).held m
    alone text := (H.alone text, IndexKey.tag {}) }

/-- Modes of the implementation, from their parts. -/
abbrev Src.modes (randomString : List Bytes) (model : Compiler.Committed ℕ W) (guard : Compiler.Committed ℕ G)
    (link link' : Compiler.LinkProof ℕ) (batch : Mode → Compiler.Batch ℕ Compiler.ProofFiles ℕ) : Compiler.Modes Mode W G ℕ :=
  { Name := ℕ, Proof := Compiler.ProofFiles, randomString, model, safeguard := some guard, modelLink := link, safeguardLink := link', batch }

variable (P) in
/-- At one placement, the page's protocol is that of a sealing: the held protocol matches the tagged modes, and keys, their checks and the rounds under them agree. -/
inductive HolographicProtocol.Seals (p : P.BatchLayout) (mode : Mode) :
    (modes : Compiler.Modes (Mode × KL.Tag) W G ℕ) → KL.Paths.Sealing modes → Prop
  | mk (randomString : List Bytes) (model : Compiler.Committed ℕ W) (guard : Compiler.Committed ℕ G) (link link' : Compiler.LinkProof ℕ)
    (batch : Mode × KL.Tag → Compiler.Batch ℕ Compiler.ProofFiles ℕ) (X : KL.Paths.Sealing (Src.modes randomString model guard link link' batch))
    (out : ∀ tag, Bool → P.BatchResult → (batch (mode, tag)).Outcome) (I : PublicIndex) (index : P.index p = some I)
    (string : randomString = P.randomString)
    (weights : P.weights.Matches false model) (weightsLink : P.weights.LinkMatches false link)
    (safeguard : P.safeguard.Matches true guard) (safeguardLink : P.safeguard.LinkMatches true link')
    (online : ∀ tag, P.held.BatchMatches (p, tag) (batch (mode, tag)) (out tag))
    (key : ∀ tag sealed, let K := X.key (mode, tag) sealed; K.name = indexOracle ∧ K.shape = I.format.toShape ∧ K.root = sealed.take 32)
    (rounds : ∀ tag sealed, tag.1.drop 32 = (sealed.drop 32).take 32 → ∀ string options data data', (X.key (mode, tag) sealed).rounds string options data data' =
      (P.onlineBatch p (Iop.isSecond options) string data.1 data'.1 (sealed.drop 32)).toRounds (out tag (Iop.isSecond options)))
    (take : ∀ h tag sealed, Compiler.Check.at h (X.take (mode, tag) sealed) = some () ↔
      Check.at h (I.check (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag) :
    Seals p mode _ X

variable (P) in
/-- What the implementation's indexer makes is honest, and is what the page's indexer makes. -/
structure HolographicProtocol.Indexes (p : P.BatchLayout) (mode : Mode) {modes : Compiler.Modes (Mode × KL.Tag) W G ℕ} (X : KL.Paths.Sealing modes)
    (h : Hash) (made : KL.Paths.Indexed KL.Tag) : Prop where
  honest : X.Honest h made mode
  key : (P.indexer.evaluate h p).key = .of (made.tag, made.sealed)
  word : made.word = P.trueWord p (P.drawString.evaluate h)

end Statements
