-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerProver.lean: the prover's part of the compiler. The prover of a public-coin interactive oracle proof, which has no
access to the hash function, and the files that the compiler writes from it.
-/
import Face.Compiler

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

variable {Name Secret Weights Safeguard Verdict α : Type}

/-! ## 1. Trees -/

/-- The salt and the content of the leaf at each place. -/
abbrev Leaves : Type := ℕ → Bytes × Bytes

def levelsAbove : ℕ → List Bytes → DeterministicOracleAlgorithm (List (List Bytes))
  | 0, level => pure [level]
  | height + 1, level => do pure (level :: (← levelsAbove height (← levelAbove level)))

/-- All levels of the tree over the digests, the root last. -/
def levels (digests : List Bytes) := levelsAbove (Nat.clog 2 digests.length) digests

def top (levels : List (List Bytes)) : Bytes := (levels.getLastD []).headD (littleEndian 32 0)

/-- What climb reads. -/
def neighbours : List (List Bytes) → List ℕ → Bytes
  | level :: above :: rest, places =>
    ((places.map (· ^^^ 1)).filter fun place => place < level.length ∧ place ∉ places).flatMap (level.getD · []) ++
      neighbours (above :: rest) (places.map (· / 2)).eraseDups
  | _, _ => []

/-- A root, and what TreeShape.opening reads at given places. -/
structure Tree where
  root : Bytes
  opening : List ℕ → Bytes
  deriving Inhabited

def TreeShape.build (shape : TreeShape) (leaf : Leaves) : DeterministicOracleAlgorithm Tree := do
  let digests ← (List.range shape.leaves).mapM fun place => shape.rule.hash place (leaf place).1 (leaf place).2
  let contents (places : List ℕ) := places.flatMap fun place => (leaf place).1.take shape.rule.saltLength ++ (leaf place).2
  if shape.InFours then
    let levels ← levels (← levelOfFours digests)
    pure ⟨top levels, fun places =>
      contents places ++ ((besideInFours places).flatMap (digests.getD · (littleEndian 32 0)) ++ neighbours levels (foursAbove places))⟩
  else
    let levels ← levels digests
    pure ⟨top levels, fun places => contents places ++ neighbours levels places⟩

/-! ## 2. Strategies -/

/-- The prover of an interactive oracle proof. Each move is a function of the coins so far and of whether each search so far found
its number. It sees no state of the transcript, and a root only as content of a leaf. -/
inductive Strategy (Name α : Type) : Type
  | done (result : α)
  | message (bytes : Bytes) (next : Strategy Name α)
  | oracle (name : Name) (shape : TreeShape) (leaves : Leaves) (next : Strategy Name α)
  | coins (count : ℕ) (next : List Bytes → Strategy Name α)
  | draw (cells : List Cell) (next : List Bytes → Strategy Name α)
  | answer (names : List Name) (places : List ℕ) (marked : Bool) (next : Strategy Name α)
  /-- A proof of work; the strategy learns whether a number was found. -/
  | work (bits : ℕ) (next : Bool → Strategy Name α)

/-- The least number from the first on, among so many tries, whose test passes. -/
def search (bits : ℕ) (state : Bytes) : ℕ → ℕ → DeterministicOracleAlgorithm (Option ℕ)
  | 0, _ => pure none
  | tries + 1, first => do
    let test ← hash (tagged 44 (state ++ littleEndian 8 first))
    if number test % 2 ^ bits = 0 then pure (some first) else search bits state tries (first + 1)

/-- What Rounds.run reads, written behind the file so far. A search that finds nothing writes 0 and leaves the file at an odd length. -/
def Strategy.run [DecidableEq Name] :
    Strategy Name α → Transcript → List (Name × Tree) → Bytes → DeterministicOracleAlgorithm (Bytes × α)
  | .done result, _, _, file => pure (file, result)
  | .message bytes next, transcript, trees, file =>
    next.run { transcript with pending := transcript.pending ++ bytes } trees (file ++ bytes)
  | .oracle name shape leaves next, transcript, trees, file => do
    let tree ← shape.build leaves
    next.run (← transcript.absorb "root" tree.root) ((name, tree) :: trees) (file ++ tree.root)
  | .coins count next, transcript, trees, file => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    (next coins).run { transcript with counter := transcript.counter + count } trees file
  | .draw cells next, transcript, trees, file => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    (next values).run (← transcript.absorb "drawn" []) trees file
  | .answer names places marked next, transcript, trees, file => do
    let openings := (names.filterMap (trees.lookup ·)).flatMap (·.opening places)
    next.run (← (if marked then transcript.absorb "open" [] else transcript.flush)) trees (file ++ openings)
  | .work bits next, transcript, trees, file => do
    let transcript ← transcript.flush
    let found ← search bits transcript.state (2 ^ (bits + 9)) 0
    let nonce := littleEndian 8 (found.getD 0)
    let mark := if found = none ∧ file.length % 2 = 0 then [0] else []
    (next found.isSome).run (← transcript.absorb "c" nonce) trees (file ++ nonce ++ mark)

/-- A first and a second attempt, each with its options. The first ends in a bit that says whether it is kept. -/
abbrev Attempts (Name α : Type) : Type := Bool → Bytes × Strategy Name (α × Bool)

/-- The options, the proof and the result of the attempt that is kept. The statement depends on the options. -/
def Attempts.write [DecidableEq Name] (attempts : Attempts Name α) (retry : Bool) (label : String) (statement : Bytes → Bytes)
    (trees : List (Name × Tree)) : DeterministicOracleAlgorithm (Bytes × Bytes × α × Bool) := do
  let attempt (second : Bool) := do
    let (options, strategy) := attempts second
    pure (options, ← strategy.run (← chain (littleEndian 32 0) label (statement options)) trees [])
  let first ← attempt false
  if retry ∧ ¬first.2.2.2 then attempt true else pure first

/-! ## 3. One committed secret -/

/-- The honest side of one commitment. The copies are numbered from 1. The attempts give an index, written before the proof in the
weights file, and the values of each copy, written in that copy's names file. The argument of type List Bytes is the public random string;
the attempts also take the anchor's root and the point, which stand in the seal. The first move of an attempt has to open the seal. -/
structure Committed.Prover (part : Committed Name Secret) where
  secret : Secret
  randomness : part.Randomness
  copy : List Bytes → ℕ → Leaves
  attempts : List Bytes → Bytes → Bytes → Attempts Name (Bytes × (ℕ → Bytes))

/-- What Committed.check reads, and for each copy what a batch takes over. The default values stand for no commitment. -/
structure Release (Name : Type) where
  commitment : Commitment := fun _ => false
  weightsFile : Bytes := []
  namesFile : ℕ → Bytes := fun _ => []
  statement : ℕ → DeterministicOracleAlgorithm Bytes := fun _ => pure (List.replicate 96 0)
  trees : ℕ → List (Name × Tree) := fun _ => []
  data : ℕ → Bytes × Bytes := fun _ => ([], [])

def Committed.release [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) :
    DeterministicOracleAlgorithm (Release Name) := do
  let anchor ← part.anchor.2.build (part.leaf string prover.secret prover.randomness)
  let copies ← (List.range part.copies).mapM fun i => part.copy.2.build (prover.copy string (i + 1))
  let levels ← levels (← copies.mapM fun tree => hash (tagged 21 tree.root))
  let point ← part.point anchor.root
  let sealed ← part.sealShape.build (part.sealLeaf string prover.secret prover.randomness anchor.root point)
  let commitment ← part.commitment sealed.root
  let start := part.configuration ++ (← part.fileHashes)
  let (options, proof, (index, values), _) ← (prover.attempts string anchor.root point).write (retry := true) part.label
    (start ++ · ++ sealed.root ++ top levels) [(part.anchor.1, anchor), (part.sealName, sealed)]
  let weightsFile := options ++ sealed.root ++ top levels ++ index ++ proof
  let tree (copy : ℕ) := copies.getD (copy - 1) default
  pure
    { commitment, weightsFile
      namesFile copy := littleEndian 4 copy ++ (tree copy).root ++ neighbours levels [copy - 1] ++ values copy
      statement copy := do
        pure (digestBytes commitment ++ (← hash (tagged 9 (weightsFile.take (66 + part.indexLength)))) ++
          (← hash (tagged 9 (littleEndian 4 copy ++ (tree copy).root ++ values copy))))
      trees copy := [(part.copy.1, tree copy)]
      data copy := (index, values copy) }

/-! ## 4. A batch, its clients, its bit check -/

variable (protocol : Protocol Weights Safeguard Verdict)

/-- A seat is what the prover puts into a slot: a request with its masks and salts. -/
structure Seat where
  (prompt output : List Token)
  (salt masks replySalt replyMask verdictSalt verdictMasks nameSalt : Bytes)

/-- The honest side of both commitments. -/
structure Protocol.Committers where
  model : protocol.model.Prover
  safeguard : ∀ part, protocol.safeguard = some part → part.Prover

/-- The honest side of a batch. Its proof takes the arguments of Protocol.rounds but the options. -/
structure Protocol.Prover where
  copy : ℕ
  free : Bytes
  seat : ℕ → Seat
  attempts : List Bytes → Bytes × Bytes → Bytes × Bytes → Attempts protocol.Name protocol.Outcome

variable (committers : protocol.Committers) (prover : protocol.Prover)

def Protocol.release : DeterministicOracleAlgorithm (Release protocol.Name × Release protocol.Name) := do
  let string ← drawString protocol.randomString
  pure (← protocol.model.release string committers.model,
    ← protocol.safeguard.pelim (pure {}) fun part mem => part.release string (committers.safeguard part mem))

/-- What Protocol.checkBatch reads, given the three seals of each slot; with it the tree of slots and the outcome. -/
def Protocol.writeBatch (seals : List Bytes) (retry : Bool) :
    DeterministicOracleAlgorithm (ProofFiles × List (List Bytes) × protocol.Outcome) := do
  let (model, safeguard) ← protocol.release committers
  let slots ← levels (← seals.mapM fun sealed => hash (tagged 22 sealed))
  let before := protocol.configuration ++ (← protocol.model.fileHashes) ++ (← model.statement prover.copy)
  let after := top slots ++ prover.free ++ (← safeguard.statement prover.copy)
  let attempts := prover.attempts (← drawString protocol.randomString) (model.data prover.copy) (safeguard.data prover.copy)
  let (options, proof, outcome, _) ← attempts.write retry protocol.label (before ++ · ++ after)
    (model.trees prover.copy ++ safeguard.trees prover.copy)
  pure (⟨model.weightsFile, model.namesFile prover.copy, options ++ top slots ++ prover.free ++ proof, [],
    safeguard.commitment, safeguard.weightsFile, safeguard.namesFile prover.copy⟩, slots, outcome)

/-- A seal is the hash of a salt and what it hides. The seals of the request, of a name, which Protocol.checkClient and
Protocol.bitCheck do not open, and of the verdict. -/
def Protocol.seals (seat : Seat) (name : Bytes) : DeterministicOracleAlgorithm (Bytes × Bytes × Bytes) := do
  let replySeal ← hash (tagged 23 (seat.replySalt ++ seat.replyMask))
  let head := protocol.prompts.head seat.prompt
  let text := protocol.prompts.text seat.prompt
  pure (← hash (tagged 6 (seat.salt ++ seat.masks ++ head ++ replySeal ++ wordBytes text ++ wordBytes seat.output)),
    ← hash (tagged 26 (seat.nameSalt ++ name)),
    ← (if protocol.safeguard.isSome then hash (tagged 24 (seat.verdictSalt ++ seat.verdictMasks)) else pure (littleEndian 32 0)))

/-- **The compiled prover**, given a name for each slot: by slot, what Protocol.checkClient reads and the file that
Protocol.bitCheck reads. -/
def Protocol.prove (name : ℕ → Bytes) : DeterministicOracleAlgorithm (ℕ → ProofFiles × Bytes) := do
  let seals ← (List.range protocol.slots).mapM fun slot => protocol.seals (prover.seat slot) (name slot)
  let (files, slots, _) ← protocol.writeBatch committers prover (seals.map fun (request, name, verdict) => request ++ name ++ verdict)
    (retry := true)
  pure fun slot =>
    let seat := prover.seat slot
    let (request, name, verdict) := seals.getD slot default
    let client := [0] ++ littleEndian 4 slot ++ name ++ verdict ++ seat.salt ++ seat.masks ++ seat.replySalt ++ seat.replyMask
    let evidence := littleEndian 4 slot ++ request ++ name ++ seat.verdictSalt ++ seat.verdictMasks
    ({ files with client := client ++ neighbours slots [slot] }, evidence ++ neighbours slots [slot])

end FlashProve.Compiler
