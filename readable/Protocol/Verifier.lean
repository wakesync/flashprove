-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The verifier's programs for one key. -/
import Protocol.Long.Batch
import Protocol.Hiding.ClassProof
import Protocol.CommitProof
import Protocol.ForProofs.Budgets
import Protocol.Chain.Schedule
import Protocol.Mixed.Schedule
import Protocol.Mixed.Format
import Protocol.Key
import Protocol.Floats.Laid
import KL.Lineup
namespace Readable

/-- All that the text reads: the statement, the work ahead of a batch's queries, and by program the author's choices. -/
structure Inputs where
  (lineup : KL.Ends.Lineup) (terms : KL.Ends.Terms)
  /-- Slots, whether requests share them, listed scores, highest temperature, and the bits of a verdict that aren't shown. -/
  (slots : ℕ) (packed : Bool) (scores hottest : ℕ) (unshown : List ℕ)
  /-- The entries in a row of the model commitment, and the length of its code. -/
  (rowLength symbols queryWork : ℕ)
  choices : String → Choices
  /-- The numbers of the circuits among the files. -/
  (batchFile : ℕ := 0) (modelFile : ℕ := 3) (guardFile : ℕ := 7)
/-- A function's frames of both commitments, its programs, and its bound on bits. -/
structure Texts where
  (modelFrame guardFrame : Frame) (modelProof guardProof batch : Text) (verdicts : ℕ)
  /-- Where its tensors lie. -/
  layout : Option KL.Bridge.Layout
/-- In order: ten bits (the fastest) up to 8K and beyond, classes, bf16 for short and long requests, and functions/hybrid. -/
@[nospecialize, noinline] def Inputs.texts (x : Inputs) : Except String Texts := let spans := x.terms.rows / 32
  match x.lineup with
  | .ten settings => let _ : Model := { x with settings, cards := 8, spans, slots := x.slots / 8 / if x.packed then spans else 1 }
    pure ⟨modelFrame, guardFrame, modelProof x.modelFile, guardProof x.guardFile,
      batchText x.queryWork x.batchFile, verdicts, laidOut⟩
  | .every S plan atOnce => let _ : Model := { x with settings := S.1, cards := 8, spans := spans / 8 }
    pure ⟨modelFrame, guardFrame, modelProof x.modelFile, guardProof x.guardFile,
      Model.Long.batchText plan atOnce x.queryWork x.batchFile, verdicts, laidOut⟩
  | .menu ⟨.made host lines⟩ ⟨some cells⟩ | .menu ⟨.far host lines⟩ ⟨some cells⟩ => do
    let K : Menu.Class := { x with host, cells, cards := 8, spans, slots := x.slots / 8 / spans, file := x.choices "words" }
    let K := if x.lineup matches .menu ⟨.far ..⟩ _ then { K with spans := 256, slots := 2, chunks := spans / 256 } else K
    let _ := K.outline Menu.allChannels; let Y ← K.once.shapes
    pure ⟨(K.once.laid Y).1, guardFrame, K.once.commitProof Y lines x.modelFile, guardProof x.guardFile,
      K.batch Y x.queryWork x.batchFile, verdicts, none⟩
  | .exact frame _ _ n => let _ : Bfloat := { x with frame, cards := 8, spans, atOnce := 1024 * n
                                                     slots := x.slots / 8 / if x.packed then spans else 1 }
    pure ⟨Bfloat.stackFrame, guardFrame, Bfloat.modelProof x.modelFile, guardProof x.guardFile,
      Bfloat.batchText x.queryWork x.batchFile, verdicts,
      Bfloat.laidOut (KL.Bf16.words frame) [] Bfloat.oracles⟩
  | .far frame _ _ piece setting =>
    let _ : Far := { x with frame, piece, setting, cards := 8, spans := frame.turns / 32, atOnce := 0
                            slots := x.slots * (x.terms.rows / frame.turns) / 8 }
    pure ⟨Bfloat.stackFrame, guardFrame, Bfloat.modelProof x.modelFile, guardProof x.guardFile,
      Chain.batchText x.queryWork x.batchFile, verdicts,
      Bfloat.laidOut (KL.Bf16.words frame) [] Bfloat.oracles⟩
  | .hybrid frame sizes _ _ n =>
    let _ : Mixed := { x with frame, sizes, cards := 8, spans, slots := x.slots / 8, atOnce := 1024 * n }
    pure ⟨Bfloat.stackFrame Mixed.oracles, guardFrame, Mixed.modelProof x.modelFile, guardProof x.guardFile,
      Mixed.batchText x.queryWork x.batchFile, verdicts,
      Bfloat.laidOut (sizes.plan frame).shapes [("all/tenants", [volume Mixed.tenants.rows])] Mixed.oracles⟩
  | _ => throw "no text for this function"
/-- passes is the check of a program's circuit (Program.compiles in Direct/CircuitCompiled). -/
def key (x : Inputs) (passes : Program → Bool := fun _ => true) : Except String Key := do
  let ⟨modelFrame, guardFrame, modelProof, guardProof, batchText, verdicts, _⟩ ← x.texts
  let expand (name : String) (text : Text) := text.expandChecked (x.choices name) passes
  let committed (f : Frame) (commit link : Program) : Committed :=
    ⟨f.cards * f.rows.sum, 0, f.length, f.randomness, padStartOf f.randomness, f.n, f.copy.n, commit, link⟩
  let batch ← expand "proof" batchText
  pure { x with
    weights := committed modelFrame (← expand "ranges" modelProof) (← expand "link" (linkText modelFrame))
    safeguard := committed guardFrame (← expand "guard" guardProof) (← expand "guard-link" (linkText guardFrame))
    batch, kinds := batch.kinds, strings := matrixStrings, verdicts
    slots := batch.own.head!.shape.prod, spans := if x.packed then x.terms.rows / 32 else 1 }
end Readable
