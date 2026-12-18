-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/MakerI.lean: THE maker of world I, at secrets, texts and a law of what is told. The start is startLaw. A draft is drawn so: tape, what
is told, the bytes of the seals, labels; it is cut off unless the first attempt is kept, its searches find their numbers, its addresses are distinct and
listed, and "follows" holds (the masks follow, on the service's side); its program asks the two heads of each secret of the table (statementsOf); the file
is the batch from what is kept at the labels (draftA: tree of slots, first attempt). Public: the tree of slots, the states, cells and tries, and the
trees of the proof where they are opened; shown again: the start's entries under the copy where the batch opens it; hidden: the rest.
A draft reads the randomness only through a Value: what is kept, the provers, the start's log (draftLaw), and the tape only through the prover and the slots
(draftFrom takes their law). Definitions only.
-/
import Hide.Twin2.Start
import Hide.Twin2.Render

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict : Type}

/-! ## 1. A batch with addresses -/

/-- The addresses of a batch: the leaves of the tree of slots, its nodes, and the first attempt. -/
inductive Bd
  | slot (place : ℕ)
  | slots (a : Ad)
  | proof (a : Ad)
  deriving DecidableEq

/-- Kept.writeBatchFrom behind the heads, first attempt only, with addresses; with the bit that says whether the attempt is kept. -/
def draftA (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : protocol.Prover) (seals : List Bytes) (statements : Bytes × Bytes) :
    Addr Bd ((ProofFiles × List (List Bytes) × protocol.Outcome) × Bool) := do
  let leaves ← seals.zipIdx.mapM fun sealed => ask (Bd.slot sealed.2) (tagged 22 sealed.1)
  let slots ← levelsA Bd.slots 0 1 (Nat.clog 2 leaves.length) leaves
  let before := protocol.configuration ++ kept.hashes ++ statements.1
  let after := top slots ++ prover.free ++ statements.2
  let attempts := prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)
  let (options, proof, outcome, isKept) ← writeA (fun _ => Bd.proof) attempts false protocol.label (before ++ · ++ after)
    ((kept.model.trees prover.copy).map ((copyNames protocol).1, ·) ++ (kept.safeguard.trees prover.copy).map ((copyNames protocol).2, ·))
  pure ((⟨kept.model.weightsFile, kept.model.namesFile prover.copy, options ++ top slots ++ prover.free ++ proof, [],
    kept.safeguard.commitment, kept.safeguard.weightsFile, kept.safeguard.namesFile prover.copy⟩, slots, outcome), isKept)

/-- The play of the first attempt at the labels. It doesn't read the copies: they are left out. -/
def draftPlay (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : protocol.Prover) (ω : Bd → Digest) :=
  ((prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)) false).2.play (tossesAt ω Bd.proof) [] [] []

/-- The class of each address of a batch. -/
def draftClass (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : protocol.Prover) (ω : Bd → Digest) : Bd → Class
  | .slot _ | .slots _ => .now
  | .proof a => proofClass (draftPlay protocol kept prover ω) a

/-- The shape of the copies of a secret (0 the model, 1 the safeguard) and the name under which a batch reads them. -/
def copyShape (protocol : Protocol Weights Safeguard Verdict) (secret : ℕ) : TreeShape :=
  if secret = 0 then protocol.model.copy.2 else (protocol.safeguard.map (·.copy.2)).getD protocol.model.copy.2

/-- The places at which the moves open the copy of a secret. Under one name for both, the second copy is never opened. -/
def copyOpened (protocol : Protocol Weights Safeguard Verdict) (moves : List (Move protocol.Name)) (secret : ℕ) : Finset ℕ :=
  if secret = 0 then FlashProve.Compiler.opened moves (copyNames protocol).1 else openedSecond moves (copyNames protocol).1 (copyNames protocol).2

/-- **Shown again**: the start's entries under the batch's copy, where the moves open it. -/
def shownAgain (protocol : Protocol Weights Safeguard Verdict) (log : List (Addr.Entry At)) (copy : ℕ) (moves : List (Move protocol.Name)) : Entries :=
  logEntries (log.filter fun e => ∃ secret a, e.1 = At.copy secret copy a ∧ Seen (copyShape protocol secret) (copyOpened protocol moves secret) a)

/-! ## 2. The draft as a file -/

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- All that a draft reads of the start: what is kept, the provers, the start's log. -/
structure Value (protocol : T.Mode → Protocol T.Weights Safeguard Verdict) (Tape : T.Mode → Type) where
  kept : Kept
  provers : ∀ mode, Tape mode → List (List Token × List Token) → (protocol mode).Prover
  log : List (Addr.Entry At)

/-- The three seals of each slot, as Protocol.writeBatch takes them. -/
def sealLeaves (mode : T.Mode) (drawn : ℕ → Bytes) : List Bytes :=
  (List.range (protocol mode).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (sealAt (protocol := protocol) mode drawn slot kind)

/-- The draft at labels and heads. -/
def draftRun (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (drawn : ℕ → Bytes) (ω : Bd → Digest) (statements : Bytes × Bytes) :=
  Addr.labRun ω (draftA (protocol mode) kept prover (sealLeaves (protocol := protocol) mode drawn) statements)

/-- **The draft as a file.** -/
def draftFiled (mode : T.Mode) (value : Value protocol Tape) (prover : (protocol mode).Prover) (told : Told Report) (drawn : ℕ → Bytes) (ω : Bd → Digest)
    (statements : Bytes × Bytes) : Filed (Draft (Σ mode, (protocol mode).Outcome) × Told Report) :=
  let out := draftRun mode value.kept prover drawn ω statements
  let cls := draftClass (protocol mode) value.kept prover ω
  { result := (⟨out.1.1.1, top out.1.1.2.1, ⟨mode, out.1.1.2.2⟩, fun slot => ⟨sealAt (protocol := protocol) mode drawn slot 0,
      sealAt (protocol := protocol) mode drawn slot 1, sealAt (protocol := protocol) mode drawn slot 2, sealAt (protocol := protocol) mode drawn slot 3,
      (prover.seat slot).salt, (prover.seat slot).replySalt, neighbours out.1.1.2.1 [slot]⟩⟩, told)
    now := logEntries (out.2.filter fun e => cls e.1 = .now)
    shut := logEntries (out.2.filter fun e => ¬ cls e.1 = .now)
    again := shownAgain (protocol mode) value.log prover.copy (draftPlay (protocol mode) value.kept prover ω).moves }

/-- What cuts a draft off, but for the table: the copy is one of the copies, the first attempt is kept, the searches find, and at all heads the addresses are
distinct and listed and no input has a prescribed value; the copies are opened inside their leaves. -/
def DraftOk (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (drawn : ℕ → Bytes)
    (ω : Bd → Digest) : Prop :=
  let play := draftPlay (protocol mode) kept prover ω
  1 ≤ prover.copy ∧ prover.copy ≤ (protocol mode).model.copies ∧ play.result.2 = true ∧ HashCore.Hide.Twin2.Finds ω Bd.proof play.moves 0 ∧
    (∀ secret, ∀ place ∈ copyOpened (protocol mode) play.moves secret, place < (copyShape (protocol mode) secret).leaves) ∧
    ∀ statements, let log := (draftRun mode kept prover drawn ω statements).2
      (log.map (·.1)).Nodup ∧ (∀ e ∈ log, e.1 ∈ S mode) ∧ ∀ e ∈ log, v e.2.1 = none

/-- What a draft reads of the tape: the prover and the slots of the requests. -/
abbrev Seated (protocol : T.Mode → Protocol T.Weights Safeguard Verdict) (mode : T.Mode) : Type := (protocol mode).Prover × (ℕ → ℕ)

/-- What differs between the two sides in a draft: the texts, the law of what is told given the slots, and a further cut ("the masks follow"). -/
structure Side (protocol : T.Mode → Protocol T.Weights Safeguard Verdict) (Report : Type) where
  texts : Batch T.Mode → List (List Token × List Token)
  told : Batch T.Mode → (ℕ → ℕ) → PMF (Told Report)
  follows : ∀ batch : Batch T.Mode, Seated protocol batch.mode → (protocol batch.mode).Outcome → Prop

/-- **The law of a draft in world I, from a law of provers and slots.** Two laws that are equal give one law of files: so fresh salts may be put in. -/
def draftFrom (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (side : Side protocol Report) (value : Value protocol Tape) (batch : Batch T.Mode)
    (seated : PMF (Seated protocol batch.mode)) : FileLaw (Draft (Σ mode, (protocol mode).Outcome) × Told Report) :=
  seated.bind fun seated => (side.told batch seated.2).bind fun told =>
    (lawOf (drawList (4 * (protocol batch.mode).slots) 32)).bind fun drawn => (Addr.labLaw (S batch.mode)).map fun ω =>
      if DraftOk S v batch.mode value.kept seated.1 drawn ω ∧ side.follows batch seated (draftPlay (protocol batch.mode) value.kept seated.1 ω).result.1 then
        some ((statementsOf value.kept seated.1.copy).withValues v >>= fun statements =>
          pure (draftFiled batch.mode value seated.1 told drawn ω statements))
      else none

/-- The provers and slots of a drawn tape. -/
def seatedAt (side : Side protocol Report) (value : Value protocol Tape) (batch : Batch T.Mode) : PMF (Seated protocol batch.mode) :=
  (lawOf (honest.seededTape batch.mode)).map fun tape => (value.provers batch.mode tape (side.texts batch), honest.slot tape)

/-- **The law of a draft in world I**, from a value. -/
def draftLaw (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (side : Side protocol Report) (value : Value protocol Tape) (batch : Batch T.Mode) :
    FileLaw (Draft (Σ mode, (protocol mode).Outcome) × Told Report) :=
  draftFrom S v side value batch (seatedAt honest side value batch)

/-! ## 3. The maker -/

/-- The letters of the maker of world I: the listed addresses, the prescribed values, the cut and the classes of the start. -/
structure Letters (T : ServiceTypes) where
  atStart : Finset At
  atBatch : T.Mode → Finset Bd
  values : BitString → Option Digest
  ok : T.Randomness → (At → Digest) → Prop
  cls : T.Randomness → (At → Digest) → At → Class

/-- The value of what world I keeps. -/
def valueOf (secrets : Secrets) (k : KeptI T) : Value protocol Tape :=
  ⟨k.kept, fun mode => honest.strategy mode secrets k.randomness, k.log⟩

/-- **The maker of world I.** -/
def _root_.FlashProve.Compiler.Honest.makerI (L : Letters T) (secrets : Secrets) (string : List Bytes) (side : Side protocol Report) :
    MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report where
  Kept := KeptI T
  start := startLaw honest L.atStart L.values L.ok L.cls secrets string
  draft k batch := draftLaw honest L.atBatch L.values side (valueOf honest secrets k) batch

end FlashProve.Compiler.Twin2
