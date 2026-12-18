-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvMany.lean: several batches on one reading of the kept file and the one-time proofs. -/
import KL.KlvKept
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)

variable (log : Bool) (c c' : Commitment) (f : Shared) (read : ByteArray → Option Kept) (digest a : ByteArray) (later : Option ByteArray × Option ByteArray)
def opened : Option (Kept × Option (Link ℕ × Link ℕ)) :=
  (if L (blake false a) = L digest then read a else none).map fun k => (k, k.heads log c c' f later (k.papers.lists.isEmpty ∧ later = (none, none)))
def onOpened [SlotsRead] (o : Option (Kept × Option (Link ℕ × Link ℕ))) (proof : ByteArray) (layout : Option ByteArray) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  match o.filter (·.1.papers.lists.isEmpty = layout.isNone) with
  | some (k, h) =>
    let S := match layout with | none => { k.papers with spans := 1, room := #[] } | some b => k.papers.under b
    let found := if layout.all (k.papers.Fits ·) then h.bind fun q => told "batch" <| File.batch (blake true) (Hash.drawn true) S.describe q.1 q.2 (online S true log k.batch) proof else none
    (clients S true found all, readingsBy S found evidence)
  | none => (all.map fun _ => false, none)
/-- **Each batch is answered as in a call of its own.** -/
theorem onOpened_eq [SlotsRead] (proof layout all evidence) :
    onOpened log (opened log c c' f read digest a later) proof layout all evidence = onKept log c c' { f with batch := proof } read digest a layout later all evidence := by
  unfold onOpened opened onKept
  generalize (if L (blake false a) = L digest then read a else none) = r
  obtain _ | k := r; · rfl
  simp only [Option.map_some, Option.filter_some]
  by_cases e : k.papers.lists.isEmpty = layout.isNone; swap; · simp [e]
  simp only [e, decide_true, if_true, Kept.run, Option.isNone_iff_eq_none]
  refine congrArg (fun x => (clients _ true x all, readingsBy _ x evidence)) (if_congr Iff.rfl ?_ rfl)
  by_cases p : later = (none, none) <;> cases layout <;> simp only [p, decide_true, decide_false, if_true, if_false, and_self, true_and, false_and, reduceCtorEq] <;> rfl
end KL.Klv
