-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedBatch.lean: the service that keeps its release (Hide/Twin2/Kept), cut, as a world of programs with salted commitments (Hide/Twin2/SealedWorld):
the four seals of a slot are commitments, a client's file opens two of them, a bit check the two others. Definitions only.
The cut: a batch aborts unless the program of its first attempt asks at most "asks" questions, its options have two bytes, that attempt is kept, and the masks follow (Honest.MasksFollow).
"live" says whether bit checks are answered.
-/
import Hide.Twin2.SealedWorld
import Hide.Twin2.DraftedA
import Hide.Twin2.Program
import Hide.Twin2.Retry

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

/-! ## 1. Salts, indices, inputs -/

/-- The first 32 bytes of a salt. -/
abbrev Salt : Type := Fin (256 ^ 32 - 1 + 1)
/-- Batch, slot, kind: 0 request, 1 name, 2 verdict, 3 reply, as in Honest.drafter. -/
abbrev Ix (batches slots : ℕ) : Type := Fin batches × Fin slots × Fin 4

def ix {batches slots : ℕ} (batch slot : ℕ) (kind : Fin 4) : Option (Ix batches slots) :=
  if h : batch < batches ∧ slot < slots then some (⟨batch, h.1⟩, ⟨slot, h.2⟩, kind) else none

variable {ι : Type}

/-- A commitment at an index; outside the indices, a question at the salt 0. -/
def comAt (i : Option ι) (x : Salt → BitString) : G ι Salt Digest :=
  match i with
  | some i => .com i x .done
  | none => .ask (x default) .done

def opnAt (i : Option ι) (x : Salt → BitString) (l : Digest) : G ι Salt Salt :=
  match i with
  | some i => .opn i x l .done
  | none => .done default

def salt32 (salt : Salt) : Bytes := littleEndian 32 salt.val
/-- A salt with other first 32 bytes. -/
def resalted (salt : Salt) (old : Bytes) : Bytes := salt32 salt ++ old.drop 32

/-- The four labels of a slot, by kind. -/
abbrev Labels : Type := Fin 4 → Digest

variable {Weights Safeguard Verdict : Type}

/-- The inputs of the four seals of a seat (Protocol.seals at the name 0), by kind, as functions of the first 32 bytes of the salt. The salts of 40 bytes keep
the seat's last 8. -/
def sealInput (protocol : Protocol Weights Safeguard Verdict) (seat : Seat) (reply : Digest) : Fin 4 → Salt → BitString
  | 0, salt => bits (tagged 6 (resalted salt seat.salt ++ seat.masks ++ protocol.prompts.head seat.prompt ++ digestBytes reply ++
      wordBytes (protocol.prompts.text seat.prompt) ++ wordBytes seat.output))
  | 1, salt => bits (tagged 26 (salt32 salt ++ littleEndian 32 0))
  | 2, salt => bits (tagged 24 (salt32 salt ++ seat.verdictMasks))
  | 3, salt => bits (tagged 23 (resalted salt seat.replySalt ++ seat.replyMask))

/-- Protocol.seals as a program with commitments, in its order of questions. -/
def sealG (protocol : Protocol Weights Safeguard Verdict) (at_ : Fin 4 → Option ι) (seat : Seat) : G ι Salt Labels :=
  (comAt (at_ 3) (sealInput protocol seat default 3)).bind fun reply =>
  (comAt (at_ 0) (sealInput protocol seat reply 0)).bind fun request =>
  (comAt (at_ 1) (sealInput protocol seat reply 1)).bind fun name =>
  (if protocol.safeguard.isSome then comAt (at_ 2) (sealInput protocol seat reply 2) else .done default).bind fun verdict =>
  .done ![request, name, verdict, reply]

/-- The three seals in a leaf of the tree of slots. -/
def leafOf (labels : Labels) : Bytes := digestBytes (labels 0) ++ digestBytes (labels 1) ++ digestBytes (labels 2)

/-- One program after another, over a list. -/
def eachG {S α β : Type} (f : α → G ι S β) : List α → G ι S (List β)
  | [] => .done []
  | a :: l => (f a).bind fun b => (eachG f l).bind fun bs => .done (b :: bs)

/-! ## 2. The world -/

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What MasksFollow and told read of "before": string and coins are not read. -/
def beforeOf (secrets : Secrets) (randomness : T.Randomness) (batch : Batch T.Mode) : Before T Secrets :=
  ⟨secrets, [], batch, fun _ => ⟨default, default, default⟩, randomness⟩

abbrev OutcomeOf (protocol : T.Mode → Protocol T.Weights Safeguard Verdict) : Type := Σ mode, (protocol mode).Outcome

/-- The drafted world's state without its table. The drafts are kept without salts. -/
structure SealedState (protocol : T.Mode → Protocol T.Weights Safeguard Verdict) (Report : Type) where
  kept : Kept × T.Randomness
  drafts : List (Draft (OutcomeOf protocol) × Option (List Bytes))
  reports : List (List Report)

/-- The draft over given labels, with the salts of each slot. -/
def draftOf (mode : T.Mode) (files : ProofFiles) (tree : List (List Bytes)) (outcome : (protocol mode).Outcome) (label : ℕ → Labels) (salts : ℕ → Bytes × Bytes) :
    Draft (OutcomeOf protocol) :=
  ⟨files, top tree, ⟨mode, outcome⟩, fun slot => ⟨label slot 0, label slot 1, label slot 2, label slot 3, (salts slot).1, (salts slot).2, neighbours tree [slot]⟩⟩

variable (asks : ℕ) (live : Bool) (secrets : Secrets) (batches slots : ℕ)

/-- The drafter whose tail the world uses. -/
abbrev tailer := honest.drafter

/-- A batch. -/
def sealedBatch (state : SealedState protocol Report) (batch : Batch T.Mode) :
    OptionT (G (Ix batches slots) Salt) (Shown (proofsOnly T.Mode (List ProofFiles) Report) × SealedState protocol Report) :=
  let mode := batch.mode
  let number := state.drafts.length
  let count := (protocol mode).slots
  OptionT.mk <|
  (G.emb (honest.seededTape mode)).bind fun tape =>
  let prover := honest.strategy mode secrets state.kept.2 tape (batch.members.map fun member => (member.1.prompt, member.1.output))
  (eachG (fun slot => sealG (protocol mode) (ix number slot) (prover.seat slot)) (List.range count)).bind fun labels =>
  let label (slot : ℕ) : Labels := labels.getD slot default
  (G.emb (slotsOf (labels.map leafOf)).asExperimentStep).bind fun tree =>
  (G.emb (statementsOf state.kept.1 prover.copy).asExperimentStep).bind fun statements =>
  let first := restFirst (protocol mode) prover state.kept.1 tree statements
  if ¬ first.asExperimentStep.QueryBound asks then .done none else
  (G.emb first.asExperimentStep).bind fun written =>
  let made := restFiles (protocol mode) prover state.kept.1 tree written
  if ¬ (written.1.length = 2 ∧ written.2.2.2 = true ∧ honest.MasksFollow (beforeOf secrets state.kept.2 batch) tape made.2.2) then .done none else
  let told := honest.told (beforeOf secrets state.kept.2 batch) tape
  let now := (told.1.1, inside count told.1.2)
  let blank := draftOf mode made.1 tree made.2.2 label fun _ => ([], [])
  (eachG (fun slot =>
    if (((fitted (tailer honest) count mode batch.corrupted now blank).lookup slot).join).isSome then
      (opnAt (ix number slot 3) (sealInput (protocol mode) (prover.seat slot) default 3) (label slot 3)).bind fun reply =>
      (opnAt (ix number slot 0) (sealInput (protocol mode) (prover.seat slot) (label slot 3) 0) (label slot 0)).bind fun request =>
      .done (resalted request (prover.seat slot).salt, resalted reply (prover.seat slot).replySalt)
    else .done ([], [])) (List.range count)).bind fun salts =>
  let shown := batchShown (tailer honest) count mode batch.corrupted now (draftOf mode made.1 tree made.2.2 label fun slot => salts.getD slot default)
  .done (some ((mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
    { state with drafts := state.drafts ++ [(blank, none)], reports := state.reports ++ [told.2] }))

/-- A bit check: the seals of the verdicts are opened, then those of the names, whose salts are not shown. -/
def sealedPart (state : SealedState protocol Report) (batch : ℕ) :
    OptionT (G (Ix batches slots) Salt) (Option (ProofFiles × List Bytes × List Report) × SealedState protocol Report) :=
  OptionT.mk <|
  match live, state.reports[batch]?, state.drafts[batch]? with
  | true, some reports, some (draft, some files) => .done (some (some (draft.files, files, reports), state))
  | true, some reports, some (draft, none) =>
    let count := (protocol draft.outcome.1).slots
    (eachG (fun slot => opnAt (ix batch slot 2)
      (fun salt => bits (tagged 24 (salt32 salt ++ (tailer honest).verdictMasks draft.outcome slot (reports[slot]?.bind honest.verdictOf)))) (draft.slot slot).verdictSeal)
      (List.range count)).bind fun salts =>
    (eachG (fun slot => opnAt (ix batch slot 1) (fun salt => bits (tagged 26 (salt32 salt ++ littleEndian 32 0))) (draft.slot slot).nameSeal)
      (List.range count)).bind fun _ =>
    let files := (opened (tailer honest) (protocol honest.first).slots draft (fun slot => salt32 (salts.getD slot default)) reports).map (·.1)
    .done (some (some (draft.files, files, reports), { state with drafts := state.drafts.set batch (draft, some files) }))
  | _, _, _ => .done (some (none, state))

/-- **The service, cut, with its seals as commitments.** -/
def sealedWorld : World (OptionT (G (Ix batches slots) Salt)) (proofsOnly T.Mode (List ProofFiles) Report) where
  State := SealedState protocol Report
  start := OptionT.mk <|
    (G.emb honest.sample).bind fun randomness =>
    (G.emb (keepAt honest honest.first secrets randomness).asExperimentStep).bind fun kept =>
    .done (some ((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, ⟨(kept, randomness), [], []⟩))
  draw bound := OptionT.mk (.sample bound fun d => .done (some d))
  query state input := OptionT.mk (.ask input fun answer => .done (some (answer, state)))
  batch := sealedBatch honest asks secrets batches slots
  part state batch _ := sealedPart honest live batches slots state batch

end FlashProve.Compiler.Twin2.Seals
