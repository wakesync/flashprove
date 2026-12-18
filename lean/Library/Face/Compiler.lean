-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Compiler.lean: the third part of the compiler. A protocol without access to the hash function, and the committer, the client's
verifier and the bit check that the compiler makes of it.
-/
import Face.CompilerRounds
import Face.Service

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

/-! ## 1. Protocols -/

/-- What a protocol says of one committed secret. The secret is encoded in the leaves of an anchor tree. The anchor has an
out-of-domain sample: a point hashed from its root and the committer's answer at it; at a good point (in general any set, RoundByRound.Separates) the answer fits at most
one code word near the anchor. Root, point and answer stand in a seal (not a slot's seal), and the commitment hashes the seal's root. One anchor root can stand
under several secrets, one for each answer: compare commitments or seals, never anchor roots. A one-time proof
ties the anchor with its sample to working copies and fixes an index; a batch queries one copy, which comes with values that are tested against the index.
The argument of type List Bytes is the public random string. -/
structure Committed (Name Secret : Type) where
  (frame configuration : Bytes)
  publicFiles : List Bytes
  label : String
  (anchor copy : Name × TreeShape)
  (copies indexLength valuesLength : ℕ)
  Randomness : Type
  /-- The salt and the content of the anchor's leaf at a place. -/
  leaf : List Bytes → Secret → Randomness → ℕ → Bytes × Bytes
  /-- The point is drawn from a first state of this label, over the anchor's root and these bytes. Where several protocols share the label,
  the bytes must fix all that the good points depend on. -/
  sampleLabel : String
  sampleFrame : Bytes
  /-- The seal is a tree of one salted leaf, which holds root, point and answer: its name, its number, and the length of the answer. -/
  sealName : Name
  (sealTree answerLength : ℕ)
  /-- The salt of the seal and the answer at a point. A weights file opens both. -/
  answer : List Bytes → Secret → Randomness → Bytes → Bytes × Bytes
  /-- The verifier of the one-time proof, by two option bits. It may query the anchor and the seal. It ends in the index. -/
  rounds : List Bytes → Bytes → Rounds Name Bytes
  /-- The test of an index, the number of a copy, and the copy's values. -/
  linked : Bytes → ℕ → Bytes → Bool

/-- The last two are read only if the protocol has a safeguard. A bit check compares safeguardCommitment in either case. -/
structure ProofFiles where
  (weights names batch client : Bytes)
  safeguardCommitment : Commitment
  (safeguardWeights safeguardNames : Bytes)

/-- How a slot seals a prompt. It hashes the bytes `head` and the words `text`. No check reads `sealed`: it is the form in which the goals name a slot's prompt, and head and text fix it among the prompts that pass a test (PromptForm.Parses). -/
structure PromptForm where
  sealed : List Token → List Token
  head : List Token → Bytes
  text : List Token → List Token

/-- A protocol at fixed public files. No field can query the hash function; the fields see hash values only as coins, as the
public random string and, in a one-time proof, as the anchor's root and the point in the seal's leaf (TiesAt asks for every such root).
A batch has a fixed number of slots, one for each request. -/
structure Protocol (Weights Safeguard Verdict : Type) where
  (Name Outcome Proof : Type)
  [names : DecidableEq Name]
  files : Proof → ProofFiles
  /-- The names of the pieces of the public random string. -/
  randomString : List Bytes
  model : Committed Name Weights
  safeguard : Option (Committed Name Safeguard)
  configuration : Bytes
  /-- The label of the first state of a batch's proof. -/
  label : String
  slots : ℕ
  prompts : PromptForm
  /-- The verifier of the proof of a batch, by two option bytes and the index and values of both secrets. -/
  rounds : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds Name Outcome
  maskLength : Outcome → ℕ
  /-- A client's test, of the text only or of the reply too, at its slot, with its masks, the mask of the reply if it was given, the prompt
  and the output. -/
  holds : Bool → Outcome → ℕ → Bytes → Option Bytes → List Token → List Token → Bool
  verdictMaskLength : ℕ
  /-- What a bit check reads off a slot with its masks. -/
  verdict : Outcome → ℕ → Bytes → Option Verdict

attribute [instance] Protocol.names

/-! ## 2. One committed secret -/

variable {Name Secret Weights Safeguard Verdict : Type}

def drawString (pieces : List Bytes) : DeterministicOracleAlgorithm (List Bytes) := pieces.mapM fun piece => hash (tagged 11 piece)

def Committed.fileHashes (part : Committed Name Secret) : DeterministicOracleAlgorithm Bytes := do
  pure (← part.publicFiles.mapM fun file => hash (tagged 9 file)).flatten

/-- The point of the sample: the first coin of a state that holds the anchor's root. -/
def Committed.point (part : Committed Name Secret) (root : Bytes) : DeterministicOracleAlgorithm Bytes := do
  (Cell.coin 0).value (← chain (littleEndian 32 0) part.sampleLabel (root ++ part.sampleFrame)).state

def Committed.sealShape (part : Committed Name Secret) : TreeShape := { leaves := 1, leafLength := 64 + part.answerLength, rule := .salted part.sealTree false }

/-- The honest leaf of the seal. -/
def Committed.sealLeaf (part : Committed Name Secret) (string : List Bytes) (secret : Secret) (randomness : part.Randomness)
    (root point : Bytes) (_ : ℕ) : Bytes × Bytes :=
  let (salt, answer) := part.answer string secret randomness point
  (salt, root ++ point ++ answer)

/-- The commitment to the root of a seal. -/
def Committed.commitment (part : Committed Name Secret) (root : Bytes) : DeterministicOracleAlgorithm Commitment := do
  digestOf (tagged 7 (part.frame ++ (← part.fileHashes) ++ root))

def Committed.commit (part : Committed Name Secret) (pieces : List Bytes) (secret : Secret) (randomness : part.Randomness) :
    DeterministicOracleAlgorithm Commitment := do
  let string ← drawString pieces
  let root ← part.anchor.2.root (part.leaf string secret randomness)
  part.commitment (← part.sealShape.root (part.sealLeaf string secret randomness root (← part.point root)))

/-- Opens a seal, tests its point and gives the anchor's root. The opening stays in the file, for the proof to read. Nothing here
makes the rounds read it: soundness needs no such rule, completeness asks it (Accepts). -/
def Committed.unseal (part : Committed Name Secret) (sealRoot : Bytes) : Reading Bytes := do
  let file ← get
  let sealed := (← part.sealShape.opening sealRoot [0]).flatten
  guard ((← part.point (sealed.take 32)) = (sealed.drop 32).take 32)
  set file
  pure (sealed.take 32)

/-- What a batch takes over: bytes that fix the rest, the copy with its root, the index and the values. -/
structure Link (Name : Type) where
  statement : Bytes
  roots : List (Name × TreeShape × Bytes)
  data : Bytes × Bytes

/-- What a verifier may keep of an accepted weights file: a digest of the configuration, the commitment and the file's head, which
is the part before the proof. -/
def Committed.keep (part : Committed Name Secret) (commitment : Commitment) (weightsFile : Bytes) :
    DeterministicOracleAlgorithm Digest := do
  let head := weightsFile.take (66 + part.indexLength)
  digestOf (tagged 9 (part.configuration ++ digestBytes commitment ++ (← hash (tagged 9 head))))

/-- With a kept digest nothing behind the head of the weights file is read: neither the seal's leaf nor the one-time proof. -/
def Committed.check [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (commitment : Commitment)
    (weightsFile namesFile : Bytes) (kept : Option Digest) : Check (Link Name) := do
  let (head, copiesRoot, index) ← Reading.whole weightsFile do
    let options ← read 2
    let sealRoot ← read 32
    let copiesRoot ← read 32
    let index ← read part.indexLength
    guard (options.all (·.toNat ≤ 1) ∧ (← part.commitment sealRoot) = commitment)
    let statement := part.configuration ++ (← part.fileHashes) ++ options ++ sealRoot ++ copiesRoot
    (if kept = none then do
        let anchorRoot ← part.unseal sealRoot
        guard ((← (part.rounds string options).start part.label statement
          [(part.anchor.1, part.anchor.2, anchorRoot), (part.sealName, part.sealShape, sealRoot)]) = index)
      else do
        guard (kept = some (← part.keep commitment weightsFile))
        set ([] : Bytes))
    pure (options ++ sealRoot ++ copiesRoot ++ index, copiesRoot, index)
  Reading.whole namesFile do
    let copy ← read 4
    let root ← read 32
    guard (1 ≤ number copy)
    checkPaths part.copies copiesRoot [(number copy - 1, ← hash (tagged 21 root))]
    let values ← read part.valuesLength
    guard (part.linked index (number copy) values)
    pure { statement := digestBytes commitment ++ (← hash (tagged 9 head)) ++ (← hash (tagged 9 (copy ++ root ++ values)))
           roots := [(part.copy.1, part.copy.2, root)], data := (index, values) }

/-! ## 3. A batch, a client, a bit check -/

variable (protocol : Protocol Weights Safeguard Verdict)

/-- The digests kept for the model and for the safeguard. -/
abbrev KeptDigests : Type := Option Digest × Option Digest

/-- The proof of the batch. It gives the root of the tree of slots, which the first state holds, and the outcome. -/
def Protocol.checkBatch (commitments : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) :
    Check (Bytes × protocol.Outcome) := do
  let string ← drawString protocol.randomString
  let model ← protocol.model.check string commitments.1 files.weights files.names kept.1
  let safeguard ← (match protocol.safeguard with
    | some part => part.check string commitments.2 files.safeguardWeights files.safeguardNames kept.2
    | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) })
  Reading.whole files.batch do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32  -- any bytes; they are hashed and not tested
    let statement := protocol.configuration ++ (← protocol.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++
      safeguard.statement
    let rounds := protocol.rounds string options model.data safeguard.data
    pure (slotsRoot, ← rounds.start protocol.label statement (model.roots ++ safeguard.roots))

def wordBytes (words : List Token) : Bytes := littleEndian 4 words.length ++ words.flatMap (littleEndian 4)

/-- The client's check. The head and the text of its prompt, its output and its masks are sealed in its leaf of the tree of slots.
With textOnly it is the text check: it ties prompt and output to the slot and may leave the mask of the reply sealed. Otherwise it is the check of the reply. -/
def Protocol.checkClient (textOnly : Bool) (commitment : Commitment) (prompt output : List Token) (files : ProofFiles)
    (kept : KeptDigests := (none, none)) : Check Unit := do
  let (slotsRoot, outcome) ← protocol.checkBatch (commitment, files.safeguardCommitment) files kept
  Reading.whole files.client do
    let form ← read 1
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 40
    let masks ← read (protocol.maskLength outcome)
    let (replySeal, replyMask) ← (if form = [0] then do
        let salt ← read 40
        let mask ← read 20
        pure (← hash (tagged 23 (salt ++ mask)), some mask)
      else do
        guard (textOnly ∧ form = [1])
        pure (← read 32, none))
    let head := protocol.prompts.head prompt
    let text := protocol.prompts.text prompt
    let requestSeal ← hash (tagged 6 (salt ++ masks ++ head ++ replySeal ++ wordBytes text ++ wordBytes output))
    checkPaths protocol.slots slotsRoot [(number slot, ← hash (tagged 22 (requestSeal ++ otherSeals)))]
    guard (protocol.holds textOnly outcome (number slot) masks replyMask prompt output)

/-- The bit check: one file for each slot, which opens the seal of the verdict in the slot's leaf. -/
def Protocol.bitCheck (commitments : Commitment × Commitment) (files : ProofFiles) (evidence : List Bytes)
    (kept : KeptDigests := (none, none)) : Check (List (ℕ × Verdict)) := do
  let (slotsRoot, outcome) ← protocol.checkBatch commitments files kept
  let verdicts ← evidence.mapM fun file => Reading.whole file do
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 32
    let masks ← read protocol.verdictMaskLength
    let verdictSeal ← hash (tagged 24 (salt ++ masks))
    checkPaths protocol.slots slotsRoot [(number slot, ← hash (tagged 22 (otherSeals ++ verdictSeal)))]
    match protocol.verdict outcome (number slot) masks with
    | some verdict => pure (number slot, verdict)
    | none => failure
  guard ((verdicts.map (·.1)).Perm (List.range protocol.slots))
  pure verdicts

/-- The client's full check: the check of the reply with nothing left out, as a yes or a no. -/
def Protocol.verify (commitment : Commitment) (prompt output : List Token) (proof : protocol.Proof) :
    DeterministicOracleAlgorithm Bool := do
  pure (← (protocol.checkClient false commitment prompt output (protocol.files proof)).run).isSome

/-- The argument system of a protocol, with a model and the honest side's sampler and prover. -/
def compile (nextToken : Weights → List Token → Option Token) (sample : RandomizedOracleAlgorithm protocol.model.Randomness)
    (prove : Weights → protocol.model.Randomness → List Token → List Token → RandomizedOracleAlgorithm protocol.Proof) :
    ArgumentSystem where
  Weights := Weights
  PublicParameters := Unit
  publicParameters _ := ()
  CommitmentRandomness := protocol.model.Randomness
  Proof := protocol.Proof
  nextToken := nextToken
  sampleCommitmentRandomness := sample
  commit := protocol.model.commit protocol.randomString
  prove := prove
  verify := protocol.verify

/-- The bit check of a protocol. It reads all files but the client's own. -/
def compileBitCheck (textOnly : Bool) : BitCheck where
  ClientFiles := protocol.Proof
  Shared := ProofFiles
  Evidence := List Bytes
  Reading := Verdict
  shared proof := { protocol.files proof with client := [] }
  slot proof := number (((protocol.files proof).client.drop 1).take 4)
  check commitments prompt output proof := do
    let accepted ← (protocol.checkClient textOnly commitments.1 prompt output (protocol.files proof)).run
    pure (accepted.isSome ∧ (protocol.files proof).safeguardCommitment = commitments.2)
  read commitments shared evidence := do
    let verdicts ← (protocol.bitCheck commitments shared evidence).run
    pure fun slot => verdicts.bind (·.lookup slot)

end FlashProve.Compiler
