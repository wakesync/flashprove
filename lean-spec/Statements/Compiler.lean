-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Iop
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Digests as bytes.** A digest is written as $32$ bytes, with bit $8i + j$ of the digest as bit $j$ of byte $i$. -/
def digestBytes (digest : Digest) : Bytes :=
  littleEndian 32 (Nat.ofBits digest)

/-! **The digest of bytes.** The digest of a string of bytes is obtained by one query of the hash function, at the bits of the bytes. Each byte gives eight bits, the lowest first. -/
def digestOf (input : Bytes) : DeterministicAlgorithm Digest :=
  let bits (byte : UInt8) := (List.range 8).map byte.toNat.testBit
  .query (input.flatMap bits) .done

/-! **Hashes of bytes.** The _hash_ of a string of bytes is its digest, written as $32$ bytes. -/
def hash (input : Bytes) : DeterministicAlgorithm Bytes := do
  pure (digestBytes (← digestOf input))

/-! **Tagged inputs.** For $n \in \mathbb{N}$, the _$n$-tagged_ form of a string of bytes has odd length. A string of even length is followed by the byte $n$, and one of odd length by the bytes $0$ and $n + 128$, where $n$ and $n + 128$ are taken modulo $256$. The hash or digest of a string _with tag $n$_ is that of its $n$-tagged form. -/
def tagged (use : ℕ) (input : Bytes) : Bytes :=
  if input.length % 2 = 0 then input ++ [use.toUInt8]
  else input ++ [0, (use + 128).toUInt8]

/-! **Checks.** A _check_ is a deterministic oracle algorithm (`DeterministicAlgorithm`) that either returns a result or rejects. -/
abbrev Check : Type → Type := OptionT DeterministicAlgorithm

/-! **Parsing checks.** A _proof string_ is a string of bytes that a prover writes. A _parsing check_ is a check that takes bytes from the front of a proof string and leaves the rest to what follows it. -/
abbrev Reading : Type → Type := StateT Bytes Check

/-! **Reading $l$ bytes.** The parsing check that _reads $l$ bytes_ takes the next $l$ bytes of the proof string, and rejects if fewer are left. -/
def read (length : ℕ) : Reading Bytes
  | proofString =>
    if length ≤ proofString.length then
      pure (proofString.take length, proofString.drop length)
    else failure

/-! **Complete parsing of a proof string.** A proof string is _parsed completely_ by a parsing check if the check also rejects when bytes are left at the end. -/
def Reading.whole {α : Type} (proofString : Bytes) (reading : Reading α) :
    Check α := do
  let (result, rest) ← reading.run proofString
  guard (rest = [])
  pure result

/-! **Trees with four-leaf nodes.** The symbols of an oracle are the leaves of its hash tree. The tree _has four-leaf nodes_ if its leaf rule (`LeafRule`) says so and the number of leaves is a positive multiple of $4$. Each of its lowest nodes then has four leaves as children. In any other tree each lowest node has two. -/
def OracleFormat.InFours (format : OracleFormat) : Prop :=
  format.rule = .whole (fours := true) ∧ 4 ∣ format.symbols ∧ 0 < format.symbols

/-! **The hash of a leaf.** The hash of leaf $i$, with a salt and a symbol, depends on the leaf rule as follows.

- Salted: the symbol is followed by the salt, $i$ in $4$ bytes, the number of the tree in one byte, and $\lfloor i / 2^{32} \rfloor$ in one byte. The string is hashed with tag $1$ (`tagged`).
- Whole: the symbol is hashed without a tag.
- In $n$ chunks: let $m$ be the length of the symbol. Its first $n$ successive chunks of $\lfloor m/n \rfloor$ bytes each are hashed, and the string of their hashes is hashed in turn. Each chunk has tag $16$ unless it has $128$ bytes, and the string of hashes has tag $18$ unless $n = 8$. -/
def LeafRule.hash (rule : LeafRule) (place : ℕ) (salt content : Bytes) :
    DeterministicAlgorithm Bytes :=
  match rule with
  | .salted tree =>
    let mark := tree % 256 + 256 * (place / 2 ^ 32)
    Statements.hash (tagged 1 (content ++ salt ++
      littleEndian 4 place ++ littleEndian 2 mark))
  | .whole _ => Statements.hash content
  | .parts count => do
    let length := content.length / count
    let hashPart (i : ℕ) :=
      let part := (content.drop (length * i)).take length
      Statements.hash
        (if part.length = 128 then part else tagged 16 part)
    let digests ← (List.range count).mapM hashPart
    Statements.hash (if count = 8 then digests.flatten
      else tagged 18 digests.flatten)

/-! **Tree ascents.** A _tree ascent_ is a parsing check (`Reading`) that computes nodes of a higher level of a hash tree. Its input is a list of nodes, each with its position, of a level of $n$ nodes. It rises by one level as follows.

1. For each listed node whose neighbour exists and isn't listed, the proof string gives the neighbour in $32$ bytes. Two positions are neighbours if they differ only in the last binary digit.
2. For each listed position $i$, node $\lfloor i/2 \rfloor$ of the next level is the hash of the two neighbours, or the listed node itself if it has no neighbour.

The nodes from step 2 form the list for the next level, which has $\lceil n/2 \rceil$ nodes. If a position is listed twice, its first node counts. -/
def climb :
    ℕ → ℕ → List (ℕ × Bytes) → Reading (List (ℕ × Bytes))
  | 0, _, known => pure known
  | height + 1, width, known => do
    let places := known.map Prod.fst
    let isMissing (place : ℕ) : Bool := place < width ∧ place ∉ places
    let readNode (place : ℕ) : Reading (ℕ × Bytes) := do
      pure (place, ← read 32)
    let neighbours ← ((places.map (· ^^^ 1)).filter isMissing).mapM readNode
    let node (place : ℕ) : Bytes :=
      ((known ++ neighbours).lookup place).getD (littleEndian 32 0)
    let parent (place : ℕ) : Reading (ℕ × Bytes) :=
      if 2 * place + 1 < width then do
        pure (place,
          ← hash (node (2 * place) ++ node (2 * place + 1)))
      else pure (place, node (2 * place))
    let above ← (places.map (· / 2)).eraseDups.mapM parent
    climb height ((width + 1) / 2) above

/-! **The check of authentication paths.** This parsing check tests that given digests are at given positions, in a level of $n$ nodes, under a root. It rejects unless all positions are below $n$ and every node reached by the tree ascent (`climb`) from the digests, over $\lceil \log_2 n \rceil$ levels, equals the root. -/
def checkPaths (leaves : ℕ) (root : Bytes)
    (digests : List (ℕ × Bytes)) : Reading Unit := do
  guard (∀ digest ∈ digests, let (place, _) := digest; place < leaves)
  let top ← climb (Nat.clog 2 leaves) leaves digests
  guard (∀ node ∈ top, let (_, digest) := node; digest = root)

/-! **The ascent to four-leaf nodes.** From given hashes of leaves, each with its position, this parsing check computes the four-leaf nodes (`levelOfFours`) above them. The proof string gives, in $32$ bytes each, the hashes of the other leaves under these nodes. -/
def climbFours (known : List (ℕ × Bytes)) :
    Reading (List (ℕ × Bytes)) := do
  let places := known.map Prod.fst
  let nodes := (places.map (· / 4)).eraseDups
  let missing (i : ℕ) :=
    [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3].filter (· ∉ places)
  let readNode (place : ℕ) : Reading (ℕ × Bytes) := do
    pure (place, ← read 32)
  let beside ← (nodes.flatMap missing).mapM readNode
  let node (place : ℕ) : Bytes :=
    ((known ++ beside).lookup place).getD (littleEndian 32 0)
  let parent (i : ℕ) : Reading (ℕ × Bytes) := do
    pure (i, ← hash (node (4 * i) ++ node (4 * i + 1) ++
      node (4 * i + 2) ++ node (4 * i + 3)))
  nodes.mapM parent

/-! **Openings of a hash tree.** An _opening_ of an oracle's hash tree with a given root is a parsing check (`Reading`) that returns the symbols at given positions. For each of them the proof string gives a salt of $32$ bytes, if the leaf rule is salted, and the symbol. The authentication paths (`checkPaths`) from their hashes (`LeafRule.hash`) must lead to the root. In a tree with four-leaf nodes they start from the nodes above these hashes (`climbFours`). -/
def OracleFormat.opening (format : OracleFormat) (root : Bytes)
    (places : List ℕ) : Reading (List Bytes) := do
  let saltLength := match format.rule with
    | .salted _ => 32
    | _ => 0
  let readLeaf (place : ℕ) : Reading (Bytes × ℕ × Bytes) := do
    let salt ← read saltLength
    let symbol ← read format.symbolLength
    pure (symbol, place, ← format.rule.hash place salt symbol)
  let leaves ← places.mapM readLeaf
  let digests := leaves.map Prod.snd
  if format.InFours then
    checkPaths (format.symbols / 4) root (← climbFours digests)
  else checkPaths format.symbols root digests
  pure (leaves.map Prod.fst)

/-! **Transcripts.** A _transcript_ consists of two byte strings: the _transcript state_, and the _pending_ prover messages, which have not entered the transcript state. -/
structure Transcript where
  (state pending : Bytes)

/-! **Extension of a transcript state.** A transcript state is _extended_ by a role tag (`Verifier.run`) and data. The new state is the hash, with tag $2$ (`tagged`), of the old state, the length of the role tag in $4$ bytes, the role tag with one byte for each letter, and the data. The result is a transcript with no pending prover messages. -/
def chain (state : Bytes) (marker : String) (data : Bytes) :
    DeterministicAlgorithm Transcript := do
  let name := marker.toList.map (·.toNat.toUInt8)
  pure ⟨← hash (tagged 2 (state ++ littleEndian 4 name.length ++
    name ++ data)), []⟩

/-! **Absorption of pending prover messages.** A transcript _absorbs_ its pending prover messages by extending its state by the role tag "m" and these messages. If none are pending, it stays the same. -/
def Transcript.flush (transcript : Transcript) :
    DeterministicAlgorithm Transcript :=
  if transcript.pending = [] then pure transcript
  else chain transcript.state "m" transcript.pending

/-! **Absorption of data.** A transcript absorbs data under a role tag by absorbing its pending prover messages and then extending its state by the role tag and the data. -/
def Transcript.absorb (transcript : Transcript) (marker : String)
    (data : Bytes) : DeterministicAlgorithm Transcript := do
  chain (← transcript.flush).state marker data

/-! **Coins from a transcript state.** Coin $i$ of a transcript state is the hash, with tag $8$, of the state and $i$ in $8$ bytes. -/
def coinsFrom (state : Bytes) (count : ℕ) :
    DeterministicAlgorithm (List Bytes) :=
  let coin (i : ℕ) := hash (tagged 8 (state ++ littleEndian 8 i))
  (List.range count).mapM coin

/-! **The level above.** The level above a list of nodes consists of the hashes of the pairs of neighbours. A last node without a neighbour moves up unchanged. -/
def levelAbove : List Bytes → DeterministicAlgorithm (List Bytes)
  | left :: right :: rest => do
    pure ((← hash (left ++ right)) :: (← levelAbove rest))
  | rest => pure rest

/-! **Four-leaf nodes.** Over a list of digests, the _four-leaf nodes_ are the hashes of successive groups of four. An incomplete last group is dropped. -/
def levelOfFours :
    List Bytes → DeterministicAlgorithm (List Bytes)
  | a :: b :: c :: d :: rest => do
    pure ((← hash (a ++ b ++ c ++ d)) :: (← levelOfFours rest))
  | _ => pure []

/-! **Built trees.** A _built tree_ consists of its root and, for each list of positions, the bytes that open the tree at these positions. -/
structure Tree where
  root : Bytes
  opening : List ℕ → Bytes

/-! **Authentication paths.** Let the levels of a hash tree be given, the lowest first, with a list of positions on the lowest level. The _authentication path_ from these positions consists of the neighbours that a tree ascent reads (`climb`), level by level. -/
def neighbours : List (List Bytes) → List ℕ → Bytes
  | level :: above :: rest, places =>
    let isMissing (place : ℕ) : Bool := place < level.length ∧ place ∉ places
    ((places.map (· ^^^ 1)).filter isMissing).flatMap (level.getD · []) ++
      neighbours (above :: rest) (places.map (· / 2)).eraseDups
  | _, _ => []

/-! **Trees over digests.** The tree _over_ a list of digests has the digests as its lowest level. Each further level is the level above the last one, up to the root. It is opened by the authentication path from the given positions. Over no digests, the root is $32$ zero bytes. -/
def Tree.over (digests : List Bytes) :
    DeterministicAlgorithm Tree := do
  let addLevel (below : List (List Bytes)) (_ : ℕ) := do
    pure (below ++ [← levelAbove (below.getLastD [])])
  let levels ←
    (List.range (Nat.clog 2 digests.length)).foldlM addLevel [digests]
  pure ⟨(levels.getLastD []).headD (littleEndian 32 0),
    neighbours levels⟩

/-! **The hash tree of an oracle.** The hash tree of an oracle in a given oracle format, with a salt for each symbol, is the tree over the hashes of the symbols (`LeafRule.hash`). If the tree has four-leaf nodes (`OracleFormat.InFours`), it is the tree over these nodes instead. Its opening consists of the following, in this order:

- for each given position, the first $32$ bytes of the salt, if the leaf rule is salted, and the symbol;
- in a tree with four-leaf nodes, the hashes of the other leaves under the same nodes;
- the authentication path. -/
def OracleFormat.build (format : OracleFormat)
    (salt symbol : ℕ → Bytes) : DeterministicAlgorithm Tree := do
  let leaf (place : ℕ) := format.rule.hash place (salt place) (symbol place)
  let digests ← (List.range format.symbols).mapM leaf
  let saltLength := match format.rule with
    | .salted _ => 32
    | _ => 0
  let content (place : ℕ) := (salt place).take saltLength ++ symbol place
  if format.InFours then
    let above ← Tree.over (← levelOfFours digests)
    let opening (places : List ℕ) :=
      let nodes := (places.map (· / 4)).eraseDups
      let missing (i : ℕ) :=
        [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3].filter (· ∉ places)
      places.flatMap content ++
        (nodes.flatMap missing).flatMap (digests.getD · (littleEndian 32 0)) ++
        above.opening nodes
    pure ⟨above.root, opening⟩
  else
    let above ← Tree.over digests
    let opening (places : List ℕ) :=
      places.flatMap content ++ above.opening places
    pure ⟨above.root, opening⟩

/-! **The execution of a verifier on a proof string.** An interactive verifier $V$ (`Verifier`) is _executed on a proof string_ by a parsing check (`Reading`), which takes the prover's moves from the proof string and the coins from a transcript (`Transcript`). The check stores the oracle formats and the roots of the hash trees of all oracles so far. Data enter the transcript under a _role tag_, a short string that names their role. The moves of $V$ are treated as follows.

- _Accept_ returns the result and the transcript, called the _last transcript_. _Reject_ rejects.
- _Message_: the prover message is read and becomes pending.
- _Oracle_: the root of its tree is read, in $32$ bytes, and absorbed under the role tag "root".
- _Toss_: if $V$ asks for $d > 0$ bits of work, the pending prover messages are absorbed, and a number $n$ is read in $8$ bytes. The check rejects unless $n < 2^{d+9}$ and the hash of the transcript state and $n$, with tag $44$ (`tagged`), is a number divisible by $2^d$. Then $n$ is absorbed under the role tag "c". In all cases the pending prover messages are absorbed, the coins are taken from the transcript state (`coinsFrom`), and the empty string is absorbed under the role tag "drawn".
- _Query_: the latest oracle of this name is opened at the positions (`OracleFormat.opening`), and the check rejects if there is none. Then the pending prover messages are absorbed. -/
def Verifier.run {α : Type} :
    Verifier α → Transcript → List (ℕ × OracleFormat × Bytes) →
      Reading (α × Transcript)
  | .accept result, transcript, _ => pure (result, transcript)
  | .reject, _, _ => failure
  | .message length next, transcript, roots => do
    let message ← read length
    (next message).run { transcript with
      pending := transcript.pending ++ message } roots
  | .oracle name format next, transcript, roots => do
    let root ← read 32
    next.run (← transcript.absorb "root" root)
      ((name, format, root) :: roots)
  | .toss work count next, transcript, roots => do
    let worked ← (if work = 0 then pure transcript else do
      let flushed ← transcript.flush
      let n ← read 8
      let test ← hash (tagged 44 (flushed.state ++ n))
      guard (number n < 2 ^ (work + 9) ∧ number test % 2 ^ work = 0)
      flushed.absorb "c" n)
    let flushed ← worked.flush
    let coins ← coinsFrom flushed.state count
    (next coins).run (← flushed.absorb "drawn" []) roots
  | .query name places next, transcript, roots => do
    match roots.lookup name with
    | none => failure
    | some (format, root) =>
      let found ← format.opening root places
      (next found).run (← transcript.flush) roots

/-! **Role tags of a committed secret.** Three role tags belong to a committed secret: for its commit proof, its link proof, and its evaluation point. They are "weights", "link" and "sample" for weights, and "safeguard", "link2" and "sample2" for a safeguard. -/
structure RoleTags where
  (commit link sample : String)
def roleTags (ofSafeguard : Bool) : RoleTags :=
  if ofSafeguard then ⟨"safeguard", "link2", "sample2"⟩
  else ⟨"weights", "link", "sample"⟩

/-! **The evaluation point of a codeword.** In an encoding $S$ (`Encoding`), the _evaluation point_ of a codeword is the hash, with tag $3$, of a transcript state and $8$ zero bytes. This state extends $32$ zero bytes (`chain`) by the role tag for the evaluation point (`roleTags`), the root of the codeword's tree and the commit-key label of $S$. -/
def Encoding.point {Secret : Type} (S : Encoding Secret) (ofSafeguard : Bool)
    (root : Bytes) : DeterministicAlgorithm Bytes := do
  let start ← chain (littleEndian 32 0) (roleTags ofSafeguard).sample
    (root ++ S.label)
  hash (tagged 3 (start.state ++ littleEndian 8 0))

/-! **Salted commitments.** The _salted commitment_ to a codeword commits to the root of the codeword's tree, the evaluation point and the claimed evaluations at it. It is a hash tree whose oracle format (`OracleFormat`) has one symbol, $64$ bytes longer than the claimed evaluations, and the salted leaf rule with tree number $0$. -/
def Encoding.saltedCommitment {Secret : Type} (S : Encoding Secret) :
    OracleFormat :=
  ⟨1, 64 + S.answerLength, .salted 0⟩

/-! **The derived commitment.** The commitment _derived_ from a salted commitment is the digest, with tag $7$, of the commit-key label and the root of the salted commitment. -/
def Encoding.ofSaltedCommitment {Secret : Type} (S : Encoding Secret)
    (root : Bytes) :
    DeterministicAlgorithm Commitment :=
  digestOf (tagged 7 (S.label ++ root))

/-! **The random string.** The _random string_ $\Sigma$ consists of the hashes, with tag $11$ (`tagged`), of the names in the IOP's list (`HolographicProtocol`). These names are fixed, so the prover knows $\Sigma$ before it commits. -/
def HolographicProtocol.drawString (P : HolographicProtocol) :
    DeterministicAlgorithm (List Bytes) :=
  P.randomString.mapM fun name => hash (tagged 11 name)

/-! **Salts.** A _table of salts_ gives a byte string for each triple of numbers: a group of trees, a tree of the group and a leaf of the tree. -/
abbrev Salts : Type := ℕ × ℕ × ℕ → Bytes

/-! **The commitment to a secret.** Let $S$ be an encoding (`Encoding`), taken for weights or for a safeguard, and let $\theta$ consist of randomness for its encoder and a table of salts. The _commitment_ to a secret with randomness $\theta$ is computed as follows, given the random string $\Sigma$.

1. The tree of the codeword is built with the salts of group $0$, tree $0$ (`OracleFormat.build`).
2. The evaluation point is computed from the root of this tree (`Encoding.point`), and the honest evaluations at this point are computed.
3. The root, the evaluation point and these evaluations are put in a salted commitment (`Encoding.saltedCommitment`) with the salt of group $0$, tree $1$, leaf $0$. The result is the commitment derived from it (`Encoding.ofSaltedCommitment`). -/
def Encoding.commit {Secret : Type} (S : Encoding Secret) (ofSafeguard : Bool)
    (string : List Bytes) (secret : Secret)
    (randomness : S.EncodingRandomness × Salts) :
    DeterministicAlgorithm Commitment := do
  let (ρ, salts) := randomness
  let word ← S.word.build (salts ⟨0, 0, ·⟩) (S.encode string secret ρ)
  let point ← S.point ofSafeguard word.root
  let salt (_ : ℕ) := salts (0, 1, 0)
  let symbol (_ : ℕ) := word.root ++ point ++
    S.honestOutOfDomainAnswer string secret ρ point
  let committed ← S.saltedCommitment.build salt symbol
  S.ofSaltedCommitment committed.root

/-! **The key of an index.** An _index key_ consists of a _key identifier_ and an _index commitment_, which hides nothing, unlike the salted commitment to a secret's codeword (`Encoding.saltedCommitment`). Both are empty by default. -/
structure IndexKey where
  (identifier commitment : Bytes := [])

/-! **The root in a key.** The index commitment begins with a root of $32$ bytes. -/
abbrev IndexKey.root (key : IndexKey) : Bytes := key.commitment.take 32

/-! **The out-of-domain sample in a key.** The rest of the index commitment is an out-of-domain sample (`Encoding`), that is, an evaluation point of $32$ bytes and claimed evaluations. -/
abbrev IndexKey.sample (key : IndexKey) : Bytes := key.commitment.drop 32

/-! **The evaluation point of an index.** The evaluation point for a root is computed as for a codeword (`Encoding.point`), with the role tag "sample3" and the index label. -/
def PublicIndex.point (I : PublicIndex) (root : Bytes) :
    DeterministicAlgorithm Bytes := do
  let start ← chain (littleEndian 32 0) "sample3" (root ++ I.label)
  hash (tagged 3 (start.state ++ littleEndian 8 0))

/-! **The key identifier of an index commitment.** The key identifier for an index commitment is the hash, with tag $7$, of the index label and of the index commitment's hash with tag $9$. -/
def PublicIndex.identifier (I : PublicIndex) (committed : Bytes) :
    DeterministicAlgorithm Bytes := do
  hash (tagged 7 (I.label ++ (← hash (tagged 9 committed))))

/-! **The check of an index key.** An index key (`IndexKey`) passes its check for an index and the random string $\Sigma$ if the key identifier is that of the index commitment, the evaluation point is that of the root, and the claimed evaluations are correct evaluations at this point (`PublicIndex`). Whether they are correct may depend on the whole index. The root isn't compared with the tree of the codeword. -/
def PublicIndex.check (I : PublicIndex) (string : List Bytes)
    (key : IndexKey) : Check Unit := do
  let point := key.sample.take 32
  guard ((← I.identifier key.commitment) = key.identifier ∧
    (← I.point key.root) = point ∧
    I.IsAnswer string point (key.sample.drop 32))

/-! **The number of the index's codeword.** The codeword of the index is oracle $2^{24} + 2$. -/
abbrev indexOracle : ℕ := 2 ^ 24 + 2

/-! **Key tags.** The _key tag_ of an index key is its key identifier followed by its evaluation point. Proofs hash it. -/
abbrev IndexKey.tagBytes (key : IndexKey) : Bytes :=
  key.identifier ++ key.sample.take 32

/-! **The check of a key for an encoding.** An index key _passes_ for an encoding if it passes its check for the encoding's index (`PublicIndex.check`), with the empty string in place of the random string $\Sigma$. Without an index, only the empty key passes. -/
def Encoding.checkKey {Secret : Type} (S : Encoding Secret)
    (key : IndexKey) : Check Unit :=
  match S.index with
  | some I => I.check [] key
  | none => guard (key = {})

/-! **Commit strings and link proofs.** Let $S$ be an encoding (`Encoding`) and $C$ a commitment. A _commit string_ is a proof string for an execution of a commit IOP, and a _link proof_ is one for an execution of a link IOP. Take an index key, which isn't checked here, and a verifier for each proof attempt, evaluation point and claimed evaluations. The following parsing check (`Reading`) reads such a proof string.

1. The proof string begins with a _header_: two flag bytes, the root of a salted commitment, the hash of the root of a working copy, and the working copy's out-of-domain sample. Both flag bytes are $0$ or $1$. The first is $1$ exactly for a link proof, and the second is $1$ for a second proof attempt.
2. The commitment derived from the salted commitment (`Encoding.ofSaltedCommitment`) is $C$. The salted commitment is opened to the root of the codeword's tree, an evaluation point and claimed evaluations, where the evaluation point is the one computed from this root (`Encoding.point`).
3. The verifier for this proof attempt, evaluation point and claimed evaluations is executed on the rest (`Verifier.run`), with the codeword as oracle $1$. In a commit string it also reads the codeword of the index of $S$, if there is one, under the key's root. The transcript state starts from $32$ zero bytes. These are extended by the role tag for the commit or the link proof (`roleTags`) and by the proof label of $S$, the key tag (`IndexKey.tagBytes`), the commit-key label, the two flag bytes, the root of the salted commitment and the hash of the working copy's root.

The parsing check returns the header, the hash of the working copy's root, the working copy's out-of-domain sample, whether this is a second proof attempt, and the verifier's result. -/
def Encoding.readProof {Secret α : Type} (S : Encoding Secret)
    (ofSafeguard linking : Bool) (key : IndexKey)
    (commitment : Commitment)
    (V : (second : Bool) → (point answer : Bytes) → Verifier α) :
    Reading (Bytes × Bytes × Bytes × Bool × α) := do
  let options ← read 2
  let envelopeRoot ← read 32
  let copy ← read 32
  let sample ← read (32 + S.answerLength)
  guard (options.all (·.toNat ≤ 1) ∧
    options.head? = some (if linking then 1 else 0) ∧
    (← S.ofSaltedCommitment envelopeRoot) = commitment)
  let leaf := (← S.saltedCommitment.opening envelopeRoot [0]).flatten
  let wordRoot := leaf.take 32
  let point := (leaf.drop 32).take 32
  guard ((← S.point ofSafeguard wordRoot) = point)
  let second := options.getD 1 0 == 1
  let marker := if linking then (roleTags ofSafeguard).link
    else (roleTags ofSafeguard).commit
  let start ← chain (littleEndian 32 0) marker
    (S.proofLabel ++ key.tagBytes ++ S.label ++ options ++ envelopeRoot ++
      copy)
  let index := if linking then none else S.index
  let (result, _) ← (V second point (leaf.drop 64)).run start
    ((1, S.word, wordRoot) ::
      index.toList.map (indexOracle, ·.format, key.root))
  pure (options ++ envelopeRoot ++ copy ++ sample, copy, sample, second, result)

/-! **The check of a commit or link proof.** A commit string or a link proof for a commitment $C$ in an encoding $S$ is parsed completely (`Reading.whole`, `Encoding.readProof`). A commit string is parsed with the verifier of the commit IOP of $S$ for the random string $\Sigma$ and the key's out-of-domain sample, and a link proof with that of the link IOP for $\Sigma$ and the key's evaluation point. The verifier's result has to be the working copy's out-of-domain sample from the header. The check returns the header, the hash of the working copy's root, and this sample. -/
def Encoding.checkString {Secret : Type} (S : Encoding Secret)
    (ofSafeguard linking : Bool) (string : List Bytes) (key : IndexKey)
    (commitment : Commitment) (proofString : Bytes) :
    Check (Bytes × Bytes × Bytes) :=
  Reading.whole proofString do
    let iop second point answer := if linking
      then S.link second string point answer (key.sample.take 32)
      else S.offline second string point answer key.sample
    let (head, copy, sample, _, result) ←
      S.readProof ofSafeguard linking key commitment iop
    guard (result = sample)
    pure (head, copy, sample)

/-! **The strings of a commitment.** The _strings of a commitment_ are a commit string (`setup`), a link proof or none (`Encoding.readProof`), a working-copy string (`checkCopy`), and the key of the commit IOP's index (`IndexKey`). -/
structure SecretStrings where
  (commitString copy : Bytes)
  link : Option Bytes
  key : IndexKey := {}

/-! **The check of a working-copy string.** Let a commitment $C$, a header, the hash of a working copy's root and an out-of-domain sample be given (`Encoding.readProof`). A _working-copy string_ passes if it consists of the number $1$ in $4$ bytes followed by the root of the working copy, and the hash of this root with tag $21$ is the given one. The check returns a _commitment summary_, the root of the working copy and the sample. The commitment summary consists of $C$, the hash of the header, and the hash of the working-copy string, both with tag $9$. -/
def checkCopy (commitment : Commitment) (head copy sample : Bytes)
    (proofString : Bytes) : Check (Bytes × Bytes × Bytes) := do
  let root := proofString.drop 4
  guard (proofString.length = 36 ∧ proofString.take 4 = littleEndian 4 1 ∧
    (← hash (tagged 21 root)) = copy)
  pure (digestBytes commitment ++ (← hash (tagged 9 head)) ++
    (← hash (tagged 9 proofString)), root, sample)

/-! **The check of a commitment's strings.** For a commitment $C$ in the encoding $S$, the key passes its check (`Encoding.checkKey`), and the commit string and the link proof, if there is one, pass their checks under this key (`Encoding.checkString`). The working-copy string is then checked against the result of the last of them (`checkCopy`). -/
def Encoding.checkStrings {Secret : Type} (S : Encoding Secret) (ofSafeguard : Bool)
    (string : List Bytes) (commitment : Commitment)
    (proofStrings : SecretStrings) : Check (Bytes × Bytes × Bytes) := do
  S.checkKey proofStrings.key
  let check linking :=
    S.checkString ofSafeguard linking string proofStrings.key commitment
  let setup ← check (linking := false) proofStrings.commitString
  let (head, copy, sample) ← match proofStrings.link with
    | none => pure setup
    | some link => check (linking := true) link
  checkCopy commitment head copy sample proofStrings.copy

/-! **Proof-string tuples.** A _proof-string tuple_ consists of the strings of the commitments to the weights and to the safeguard (`SecretStrings`), the latter commitment itself, a proof string for the batch (the _batch string_) and a proof string for the client (the _client string_). -/
structure ProofStrings where
  (weights safeguard : SecretStrings)
  safeguardCommitment : Commitment
  (batch slotString : Bytes)

/-! **The client's slot.** The _client's slot_ is the little-endian value (`number`) of the four bytes after the first byte of the client string. -/
abbrev slotNumber (proofString : Bytes) : ℕ :=
  number ((proofString.drop 1).take 4)

/-! **The empty proof-string tuple.** The _empty proof-string tuple_ has only empty strings, no link proofs and empty keys, and names the commitment whose bits are all $0$. -/
def ProofStrings.empty : ProofStrings :=
  let zeros (_ : Fin 256) := false
  ⟨⟨[], [], none, {}⟩, ⟨[], [], none, {}⟩, zeros, [], []⟩

/-! **Batch headers.** The _batch header_ at a batch layout, under an index key, has the key tag (`IndexKey.tagBytes`) between the two byte strings of the batch layout (`HolographicProtocol`). -/
def HolographicProtocol.batchHeader (P : HolographicProtocol)
    (p : P.BatchLayout) (key : IndexKey) : Bytes :=
  let (label, rest) := P.describe p
  label ++ key.tagBytes ++ rest

/-! **The check of a batch string.** Let $\Pi$ be a protocol (`HolographicProtocol`) and $p$ a batch layout. The check takes an index key (`IndexKey`), the random string $\Sigma$ and, for the weights and the safeguard, a commitment summary, the root of a working copy and an out-of-domain sample (`checkCopy`).

1. The batch string is parsed completely (`Reading.whole`). It begins with two flag bytes, the root of a tree of slots, and $32$ arbitrary bytes. The first flag byte is arbitrary, and the second is $1$ exactly for a second proof attempt.
2. The verifier of the online IOP at $p$, for $\Sigma$ and the out-of-domain samples of both working copies and of the key, is executed on the rest (`Verifier.run`). The working copies are oracles $1$ and $8$, and the codeword of the index, if there is one, is read under the key's root (`indexOracle`). The transcript state starts from $32$ zero bytes. These are extended by the role tag "batch" and by the batch header (`HolographicProtocol.batchHeader`), the commitment summary for the weights, the data from step 1, and the commitment summary for the safeguard.

The check returns the root of the tree of slots, whether this is a second proof attempt, the batch result and the last transcript. The verifier's moves and $\Sigma$ aren't hashed directly, only the labels and the strings of batch layouts that the IOP gives. -/
def HolographicProtocol.checkBatchString (P : HolographicProtocol)
    (p : P.BatchLayout) (key : IndexKey) (string : List Bytes)
    (statement copy sample statement' copy' sample' proofString : Bytes) :
    Check (Bytes × Bool × P.BatchResult × Transcript) :=
  Reading.whole proofString do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let start ← chain (littleEndian 32 0) "batch"
      (P.batchHeader p key ++ statement ++ options ++ slotsRoot ++
        free ++ statement')
    let second := options.getD 1 0 == 1
    let (result, last) ←
      (P.onlineBatch p second string sample sample' key.sample).run start
        ([(1, P.weights.copy, copy), (8, P.safeguard.copy, copy')] ++
          (P.index p).toList.map (indexOracle, ·.format, key.root))
    pure (slotsRoot, second, result, last)

/-! **The check of a batch.** The check of a batch at a batch layout takes an index key, commitments to weights and to a safeguard, and a proof-string tuple. The key passes its check for the batch layout's index, if there is one (`PublicIndex.check`), both commitments pass the check of their proof strings (`Encoding.checkStrings`), and then the batch string is checked (`HolographicProtocol.checkBatchString`). -/
def HolographicProtocol.checkBatch (P : HolographicProtocol) (p : P.BatchLayout)
    (key : IndexKey)
    (commitments : ForBoth Commitment) (proofStrings : ProofStrings) :
    Check (Bytes × Bool × P.BatchResult × Transcript) := do
  let string ← P.drawString
  (P.index p).elim (pure ()) (·.check string key)
  let (statement, copy, sample) ←
    P.weights.checkStrings (ofSafeguard := false) string
    commitments.weights proofStrings.weights
  let (statement', copy', sample') ←
    P.safeguard.checkStrings (ofSafeguard := true) string
    commitments.safeguard proofStrings.safeguard
  P.checkBatchString p key string statement copy sample
    statement' copy' sample' proofStrings.batch

/-! **Algorithms under a hash override.** A _hash override_ answers each query by a deterministic oracle algorithm (`DeterministicAlgorithm`). An algorithm _under a hash override_ takes the override's answers in place of those of the hash function. -/
def DeterministicAlgorithm.underOverride {α : Type}
    (override : BitString → DeterministicAlgorithm Digest) :
    DeterministicAlgorithm α → DeterministicAlgorithm α
  | .done result => .done result
  | .query input next =>
    (override input).bind fun answer => (next answer).underOverride override

/-! **The search for a proof of work.** For $d \in \mathbb{N}$, a number $n$ _passes_ at a transcript state if the hash of the state and $n$ in $8$ bytes, with tag $44$ (`tagged`), is a number divisible by $2^d$. A _search for a proof of work_ tries the numbers below a given bound in turn. It returns the first that passes, or nothing. -/
def search (work : ℕ) (state : Bytes) (tries : ℕ) :
    DeterministicAlgorithm (Option ℕ) :=
  let solves (n : ℕ) : DeterministicAlgorithm Bool := do
    let test ← hash (tagged 44 (state ++ littleEndian 8 n))
    pure (number test % 2 ^ work = 0)
  (List.range tries).findM? solves

/-! **The proof-of-work fallback.** The _proof-of-work fallback_ is the hash override (`DeterministicAlgorithm.underOverride`) that agrees with the hash function except at certain queries that check a proof of work (`Verifier.run`). Let $1 \le d \le 32$. At the query that checks the number $2^{d+9} - 1$ at a transcript state of $32$ bytes, if no smaller number passes for $d$ at this state, the answer is the digest whose bits are all $0$. Informally, the fallback makes every search for a proof of work of at most $32$ bits succeed. Without it, a search would fail with probability about $e^{-512}$ or less. -/
def workFallback (input : BitString) : DeterministicAlgorithm Digest :=
  let bitsOf (byte : UInt8) := (List.range 8).map byte.toNat.testBit
  let bit (i : ℕ) (j : Fin 8) := input.getD (8 * i + j) false
  let byte (i : ℕ) := (Nat.ofBits (bit i)).toUInt8
  let state : Bytes := (List.range 32).map byte
  let last (bits : ℕ) : ℕ := 2 ^ (bits + 9) - 1
  let isLastTry (bits : ℕ) : Bool := input =
    (tagged 44 (state ++ littleEndian 8 (last bits))).flatMap bitsOf
  let zeros (_ : Fin 256) := false
  match (List.range' 1 32).find? isLastTry with
  | none => .query input .done
  | some bits => do
    if (← search bits state (last bits)).isNone then pure zeros
    else .query input .done

/-! **The commitment to weights.** The _commitment to weights_ $w$ with randomness $\theta$ is computed in the encoding for weights, given the random string (`Encoding.commit`). It is computed under the proof-of-work fallback (`workFallback`). -/
def HolographicProtocol.commit (P : HolographicProtocol) (weights : P.Weights)
    (randomness : P.weights.EncodingRandomness × Salts) :
    DeterministicAlgorithm Commitment :=
  DeterministicAlgorithm.underOverride workFallback do
    P.weights.commit (ofSafeguard := false) (← P.drawString) weights randomness

/-! **The commitment to a safeguard.** The _commitment to a safeguard_ $g$ is computed in the same way, in the encoding for safeguards. -/
def HolographicProtocol.commitSafeguard (P : HolographicProtocol)
    (safeguard : P.Safeguard)
    (randomness : P.safeguard.EncodingRandomness × Salts) :
    DeterministicAlgorithm Commitment :=
  DeterministicAlgorithm.underOverride workFallback do
    P.safeguard.commit (ofSafeguard := true) (← P.drawString) safeguard
      randomness

/-! **Numbers in proof strings.** A list of numbers is written as its length followed by the numbers, each in $4$ bytes. -/
def wordBytes (numbers : List ℕ) : Bytes :=
  littleEndian 4 numbers.length ++ numbers.flatMap (littleEndian 4)

/-! **Proofs.** A _proof_ $\pi$ consists of a batch layout, an index key (`IndexKey`) and a proof-string tuple (`ProofStrings`). -/
abbrev HolographicProtocol.Proof (P : HolographicProtocol) : Type :=
  P.BatchLayout × IndexKey × ProofStrings
abbrev HolographicProtocol.Proof.layout {P} : Proof P → P.BatchLayout :=
  fun (p, _, _) => p
abbrev HolographicProtocol.Proof.key {P} : Proof P → IndexKey :=
  fun (_, key, _) => key
abbrev HolographicProtocol.Proof.strings {P} : Proof P → ProofStrings :=
  fun (_, _, strings) => strings

/-! **The check of a client string.** The check takes a batch layout $p$, the results of the check of a batch string (`HolographicProtocol.checkBatchString`), a prompt $x$ and an output $y$. It passes if the following holds.

1. The client string is parsed completely (`Reading.whole`). It gives, in this order, a zero byte, a slot $s$ in $4$ bytes, two further commitments of the slot in $64$ bytes, a salt of $40$ bytes, a client mask, a second salt of $40$ bytes, and $20$ arbitrary bytes.
2. The _auxiliary commitment_ is the hash, with tag $23$ (`tagged`), of the second salt and the last $20$ bytes. The _request commitment_ is the hash, with tag $6$, of the first salt, the client mask, the auxiliary commitment, $x$ without its score, and $y$, both written as lists of numbers (`wordBytes`).
3. The hash of the request commitment and the two further commitments, with tag $22$, is at position $s$ under the root of the tree of slots (`checkPaths`).
4. The client of slot $s$ accepts $x$ and $y$ with the client mask. -/
def HolographicProtocol.checkSlotString (P : HolographicProtocol)
    (p : P.BatchLayout) (slotsRoot : Bytes) (second : Bool)
    (result : P.BatchResult) (prompt output : List Token)
        (proofString : Bytes) :
    Check Unit :=
  Reading.whole proofString do
    let zero ← read 1
    let slot ← read 4
    let otherEnvelopes ← read 64
    let salt ← read 40
    let mask ← read (P.maskLength p)
    guard (zero = [0])
    let replySalt ← read 40
    let free ← read 20
    let replyEnvelope ← hash (tagged 23 (replySalt ++ free))
    let requestEnvelope ← hash (tagged 6 (salt ++ mask ++ replyEnvelope ++
      wordBytes prompt.tail ++ wordBytes output))
    checkPaths (P.maxBatchSize p) slotsRoot
      [(number slot, ← hash (tagged 22 (requestEnvelope ++ otherEnvelopes)))]
    guard (P.acceptsSlot p second result (number slot) mask
      prompt output)

/-! **The check of a client.** The _check of a client_ takes a commitment $C$ to weights, a prompt, an output and a proof at a batch layout. It passes if the batch passes its check (`HolographicProtocol.checkBatch`), for $C$ and the commitment to the safeguard in the proof-string tuple, and then the client string does (`HolographicProtocol.checkSlotString`). -/
def HolographicProtocol.check (P : HolographicProtocol) (commitment : Commitment)
    (prompt output : List Token) (proof : P.Proof) :
    DeterministicAlgorithm Bool := do
  let (p, key, proofStrings) := proof
  let slotString : Check Unit := do
    let (slotsRoot, second, result, _) ← P.checkBatch p key
      (commitment, proofStrings.safeguardCommitment) proofStrings
    P.checkSlotString p slotsRoot second result prompt output
      proofStrings.slotString
  pure (← slotString.run).isSome

/-! **The compiled verifier.** The _compiled verifier_ is the check of a client (`HolographicProtocol.check`), under the proof-of-work fallback (`workFallback`). -/
def HolographicProtocol.verify (P : HolographicProtocol) (commitment : Commitment)
    (prompt output : List Token) (proof : P.Proof) :
    DeterministicAlgorithm Bool :=
  (P.check commitment prompt output proof).underOverride workFallback

end Statements
