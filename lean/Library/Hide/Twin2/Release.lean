-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Release.lean: the start file with an address for each question.
- releaseA, bothA: Committed.release and Protocol.release with addresses, given the string and the hashes of the public files as values.
- release_on: on a table that holds the string, Protocol.release runs as: first the hashes of the public files (preOf: questions at public inputs, asked of the
  table), then bothA without its addresses. Also with prescribed values.
- Class, startClass: what of the start's log is public at once, what a later batch on a copy shows, what stays shut.
-/
import Hide.Twin2.Kept
import Hide.Twin2.Swap
import Hide.Twin2.TreeLab

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2

local notation "Alg" => DeterministicOracleAlgorithm

variable {A Name Secret Weights Safeguard Verdict α : Type}

/-! ## 1. Addresses -/

/-- The addresses of the release. The secrets are numbered 0 (model) and 1 (safeguard). The questions at public inputs (pieces of the string, public files, heads)
have none: they are asked of the table. -/
inductive At
  | anchor (secret : ℕ) (a : Ad)
  | copy (secret copy : ℕ) (a : Ad)
  | root (secret copy : ℕ)
  | roots (secret : ℕ) (a : Ad)
  | sample (secret : ℕ) (a : Ad)
  | seal (secret : ℕ) (a : Ad)
  | commitment (secret : ℕ)
  | proof (secret : ℕ) (second : Bool) (a : Ad)
  deriving DecidableEq

/-! ## 2. The programs -/

def pointA (secret : ℕ) (part : Committed Name Secret) (root : Bytes) : Addr At Bytes := do
  cellA (At.sample secret) 0 0 (← chainA (At.sample secret) 0 (littleEndian 32 0) part.sampleLabel (root ++ part.sampleFrame)).state (Cell.coin 0)

theorem forget_pointA (secret : ℕ) (part : Committed Name Secret) (root : Bytes) : (pointA secret part root).forget = part.point root := by
  simp only [pointA, Committed.point, forget_bind, forget_chainA, forget_cellA]

/-- Attempts.write with addresses, each attempt with its own. -/
def writeA [DecidableEq Name] (i : Bool → Ad → A) (attempts : Attempts Name α) (retry : Bool) (label : String) (statement : Bytes → Bytes)
    (trees : List (Name × Tree)) : Addr A (Bytes × Bytes × α × Bool) := do
  let attempt (second : Bool) : Addr A (Bytes × Bytes × α × Bool) := do
    let (options, strategy) := attempts second
    pure (options, ← runA (i second) strategy (← chainA (i second) 0 (littleEndian 32 0) label (statement options)) trees [] ⟨0, 1, 0, 0⟩)
  let first ← attempt false
  if retry ∧ ¬first.2.2.2 then attempt true else pure first

theorem forget_writeA [DecidableEq Name] (i : Bool → Ad → A) (attempts : Attempts Name α) (retry : Bool) (label : String) (statement : Bytes → Bytes)
    (trees : List (Name × Tree)) : (writeA i attempts retry label statement trees).forget = attempts.write retry label statement trees := by
  simp only [writeA, Attempts.write, forget_bind, forget_pure, forget_chainA, forget_runA]
  congr 1
  funext first
  split_ifs <;> simp only [forget_bind, forget_pure, forget_chainA, forget_runA]

/-- Committed.release with addresses, given the hashes of the public files. -/
def releaseA [DecidableEq Name] (secret : ℕ) (part : Committed Name Secret) (string : List Bytes) (hashes : Bytes) (prover : part.Prover) :
    Addr At (Release Name) := do
  let anchor ← buildA (At.anchor secret) 0 part.anchor.2 (part.leaf string prover.secret prover.randomness)
  let copies ← (List.range part.copies).mapM fun i => buildA (At.copy secret (i + 1)) 0 part.copy.2 (prover.copy string (i + 1))
  let roots ← copies.zipIdx.mapM fun tree => ask (At.root secret (tree.2 + 1)) (tagged 21 tree.1.root)
  let levels ← levelsA (At.roots secret) 0 1 (Nat.clog 2 roots.length) roots
  let point ← pointA secret part anchor.root
  let sealed ← buildA (At.seal secret) 0 part.sealShape (part.sealLeaf string prover.secret prover.randomness anchor.root point)
  let commitment ← (Addr.query (At.commitment secret) (bits (tagged 7 (part.frame ++ hashes ++ sealed.root))) Addr.done : Addr At Commitment)
  let start := part.configuration ++ hashes
  let (options, proof, (index, values), _) ← writeA (At.proof secret) (prover.attempts string anchor.root point) (retry := true) part.label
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

/-- Committed.release with the hashes of the public files given. -/
def releaseGiven [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (hashes : Bytes) (prover : part.Prover) : Alg (Release Name) := do
  let anchor ← part.anchor.2.build (part.leaf string prover.secret prover.randomness)
  let copies ← (List.range part.copies).mapM fun i => part.copy.2.build (prover.copy string (i + 1))
  let levels ← levels (← copies.mapM fun tree => hash (tagged 21 tree.root))
  let point ← part.point anchor.root
  let sealed ← part.sealShape.build (part.sealLeaf string prover.secret prover.randomness anchor.root point)
  let commitment ← digestOf (tagged 7 (part.frame ++ hashes ++ sealed.root))
  let start := part.configuration ++ hashes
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

theorem forget_releaseA [DecidableEq Name] (secret : ℕ) (part : Committed Name Secret) (string : List Bytes) (hashes : Bytes) (prover : part.Prover) :
    (releaseA secret part string hashes prover).forget = releaseGiven part string hashes prover := by
  simp only [releaseA, releaseGiven, forget_bind, forget_pure, forget_buildA, forget_pointA, forget_writeA,
    forget_levelsA, levels, forget_mapM fun i => forget_buildA (At.copy secret (i + 1)) 0 part.copy.2 (prover.copy string (i + 1)),
    forget_mapM_idx (f := fun (tree : Tree) n => ask (At.root secret (n + 1)) (tagged 21 tree.root)) fun tree n => forget_ask _ _]
  rfl

/-- The release runs the hashing of its public files. -/
theorem release_absorbs [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) (v : BitString → Option Digest) :
    Absorbs (part.fileHashes.withValues v) ((part.release string prover).withValues v) := by
  simp only [Committed.release, Committed.commitment, skip_bind]
  refine Absorbs.bind _ fun _ => Absorbs.bind _ fun _ => Absorbs.bind _ fun _ => Absorbs.bind _ fun _ => Absorbs.bind _ fun _ => Absorbs.bind _ fun _ => ?_
  haveI := lawful
  rw [bind_assoc]
  exact Absorbs.here _ _

/-- With the hashes of its public files known to a table, the release skips them. -/
theorem release_given [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) (v : BitString → Option Digest) {T : Table}
    (asked : Asked T (part.fileHashes.withValues v)) :
    ((part.release string prover).withValues v).withValues T =
      ((releaseGiven part string ((part.fileHashes.withValues v).evaluate (asHash T)) prover).withValues v).withValues T := by
  haveI := lawful
  simp only [Committed.release, Committed.commitment, releaseGiven, skip_bind, skip_pure, asked.withValues, pure_bind, bind_assoc]

/-! ## 3. Both secrets -/

/-- **The start's questions at public inputs**: the hashes of the public files of both secrets. -/
def preOf (protocol : Protocol Weights Safeguard Verdict) : Alg (Bytes × Bytes) := do
  let model ← protocol.model.fileHashes
  let safeguard ← protocol.safeguard.elim (pure []) (·.fileHashes)
  pure (model, safeguard)

/-- Protocol.release with addresses, given the string and the hashes. -/
def bothA (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (string : List Bytes) (hashes : Bytes × Bytes) :
    Addr At (Release protocol.Name × Release protocol.Name) := do
  pure (← releaseA 0 protocol.model string hashes.1 committers.model,
    ← protocol.safeguard.pelim (pure {}) fun part mem => releaseA 1 part string hashes.2 (committers.safeguard part mem))

theorem pelim_absorbs [DecidableEq Name] (string : List Bytes) (v : BitString → Option Digest) : ∀ (o : Option (Committed Name Secret))
    (f : ∀ part, o = some part → part.Prover), Absorbs ((o.elim (pure []) (·.fileHashes)).withValues v)
      ((o.pelim (pure {}) fun part mem => part.release string (f part mem)).withValues v)
  | none, _ => Absorbs.pure _ _
  | some part, f => release_absorbs part string (f part rfl) v

theorem pelim_given [DecidableEq Name] (string : List Bytes) (v : BitString → Option Digest) {T : Table} : ∀ (o : Option (Committed Name Secret))
    (f : ∀ part, o = some part → part.Prover), Asked T ((o.elim (pure []) (·.fileHashes)).withValues v) →
    ((o.pelim (pure {}) fun part mem => part.release string (f part mem)).withValues v).withValues T =
      (((o.pelim (pure {}) fun part mem => releaseA 1 part string (((o.elim (pure []) (·.fileHashes)).withValues v).evaluate (asHash T)) (f part mem)).forget).withValues
        v).withValues T
  | none, _, _ => rfl
  | some part, f, asked => by
    show _ = (((releaseA 1 part string _ (f part rfl)).forget).withValues v).withValues T
    rw [forget_releaseA]
    exact release_given part string (f part rfl) v asked

/-- On a table that holds the string and the hashes of the public files, the release skips them. -/
theorem release_skip (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (v : BitString → Option Digest) {U : Table}
    (known : Asked U ((drawString protocol.randomString).withValues v)) (asked : Asked U ((preOf protocol).withValues v)) :
    ((protocol.release committers).withValues v).withValues U =
      (((bothA protocol committers (((drawString protocol.randomString).withValues v).evaluate (asHash U))
        (((preOf protocol).withValues v).evaluate (asHash U))).forget).withValues v).withValues U := by
  haveI := lawful
  simp only [preOf, skip_bind, asked_bind] at asked
  obtain ⟨model, safeguard, -⟩ := asked
  simp only [Protocol.release, bothA, preOf, forget_bind, forget_pure, forget_releaseA, skip_bind, skip_pure, known.withValues, pure_bind,
    release_given _ _ _ v model, pelim_given _ v _ _ safeguard, evaluate_bind, evaluate_pure]

/-- **On a table that holds the string the release runs so: first the hashes of the public files, then the program with addresses, without them.** -/
theorem release_on (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (v : BitString → Option Digest) {T : Table}
    (known : Asked T ((drawString protocol.randomString).withValues v)) :
    onTable ((protocol.release committers).withValues v) T =
      onTable ((preOf protocol).withValues v >>= fun hashes =>
        ((bothA protocol committers (((drawString protocol.randomString).withValues v).evaluate (asHash T)) hashes).forget).withValues v) T := by
  haveI := lawful
  have absorbs : Absorbs ((preOf protocol).withValues v) ((protocol.release committers).withValues v) := by
    simp only [preOf, Protocol.release, skip_bind]
    refine Absorbs.seq (Absorbs.bind _ fun _ => Absorbs.first (release_absorbs _ _ _ v) _) fun _ =>
      Absorbs.seq (Absorbs.bind _ fun _ => Absorbs.bind _ fun _ => Absorbs.first (pelim_absorbs _ v _ _) _) fun _ => Absorbs.pure _ _
  rw [← absorbs T, onTable_bind, onTable_bind]
  refine bind_congr_support fun r mem => ?_
  obtain ⟨le, asked, value⟩ := asked_after _ T r mem
  obtain ⟨known', same⟩ := known.mono le
  rw [onTable, onTable, ← run_skipping _ (Within.refl r.2), ← run_skipping (DeterministicOracleAlgorithm.withValues v (Addr.forget _)) (Within.refl r.2)]
  congr 2
  rw [value, ← same]
  exact release_skip protocol committers v known' asked

/-! ## 5. What is shown, and when -/

/-- now: public with the start's files. again: under a copy, public once a batch opens it. shut: never shown. -/
inductive Class
  | now | again | shut
  deriving DecidableEq

/-- The place of an address in its tree. -/
def locOf : Ad → Option Loc
  | .leaf _ place => some (.leaf place)
  | .part _ place index => some (.part place index)
  | .four _ index => some (.four index)
  | .node _ height index => some (.node height index)
  | _ => none

/-- The input at an address of a tree can be computed from an opening at these places (Loc.Shown). -/
def Seen (shape : TreeShape) (places : Finset ℕ) (a : Ad) : Prop := ∃ loc ∈ locOf a, loc.Shown shape places

/-- The class of an address of one proof, by its play: states, cells and tries are public, a tree's addresses where it is opened. -/
def proofClass [DecidableEq Name] (play : Play Name α) : Ad → Class
  | .state _ | .cell _ _ | .try _ _ => .now
  | a@(.leaf tree _) | a@(.part tree _ _) | a@(.four tree _) | a@(.node tree _ _) =>
    match play.sent[tree]? with
    | some (name, shape, _) => if Seen shape (opened play.moves name) a then .now else .shut
    | none => .shut

/-- The places at which a play opens the second of two given trees: none if it bears the name of the first. -/
def openedSecond [DecidableEq Name] (moves : List (Move Name)) (first second : Name) : Finset ℕ := if second = first then ∅ else opened moves second

/-- **The class of each address of the start**, by the first attempts' plays. All copies' roots and the tree over them are public at once, as every
names file is published. The two questions of the point are public too: the provers are given root and point and may send them, and no premise hides them. -/
def startClass [DecidableEq Name] (held : ℕ → Option (Held Name)) (tosses : ℕ → Tosses) : At → Class
  | .root _ _ | .roots _ _ | .commitment _ | .sample _ _ => .now
  | .copy _ _ _ => .again
  | .proof _ true _ => .shut
  | .proof secret false a => (held secret).elim .shut fun held => proofClass (held.play (tosses secret)) a
  | .anchor secret a => (held secret).elim .shut fun held =>
    if Seen held.anchor.2.1 (opened (held.play (tosses secret)).moves held.anchor.1) a then .now else .shut
  | .seal secret _ => (held secret).elim .shut fun held =>
    if (openedSecond (held.play (tosses secret)).moves held.anchor.1 held.sealed.1).Nonempty then .now else .shut

/-- The coins of the one-time proofs, read off the labels: the anchor's root, the point, the tosses. -/
def coinsOf (shape : ℕ → TreeShape) (ω : At → Digest) (secret : ℕ) : SetupCoins :=
  ⟨digestIn ((TL.of ω (At.anchor secret) 0).root (shape secret)) 0, ω (.sample secret (.cell 0 0)), fun toss index => ω (.proof secret false (.cell toss index))⟩

end FlashProve.Compiler.Twin2
