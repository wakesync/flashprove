-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program for batches, with their clients. batch.rs runs it. -/
import FV.Lower.Rounds
import FV.Lower.Own
import FV.Lower.Public
import KL.PathsKlv
namespace FV.Low
open KL.Klv (Papers Kept)
namespace Batch

/-- The papers under a layout, as in Klv.onOpened. -/
def seated (T : Papers) : Option ByteArray → Papers | none => { T with spans := 1, room := #[] } | some b => T.under b
/-- The spans of a slot, or 0 if the layout is absent or empty. -/
def spans (T : Papers) : ℕ := if T.lists.isEmpty then 0 else T.spans

/-! The inputs: 0 the proof, 1 the first state, 2 the first position; 3 to 5 the root, index and answers of the weights' head, and 6 to 8
the safeguard's; 9 and 10 the layout's first spans and depths. -/

def heads (T : Papers) : Known := ({} : Known)
  |>.set KL.dom .dom
  |>.set KL.givenZ (.raw 16 [1] 4) |>.set KL.givenAns (.raw 16 [1, T.model.rows - 1] 5)
  |>.set KL.guardZ (.raw 16 [1] 7) |>.set KL.guardAns (.raw 16 [1, T.guard.rows - 1] 8)
/-- Leaf i is made by the layout, and has the shape of layout.rs's tables. -/
def Laid (T : Papers) (i : ℕ) (depth : Bool) : Prop := (T.lists.lookup i).map (·.1) = some depth ∧ 0 < T.slots ∧ 0 < T.spans ∧
  T.part.data.lookup i = some [T.slots - 1, T.spans - 1] ∧ i ∈ T.part.book.base ∧ T.index.made.lookup i = none ∧
  i ∉ [KL.dom, KL.givenZ, KL.givenAns, KL.guardZ, KL.guardAns]
instance (T i depth) : Decidable (Laid T i depth) := by unfold Laid; infer_instance
def start (T : Papers) : Known :=
  T.lists.foldr (fun q k => if Laid T q.1 q.2.1 then k.set q.1 (.marks [T.slots - 1, T.spans - 1] (9 + q.2.1.toNat)) else k) (Public.added T (heads T))
def roots (T : Papers) : Roots := let a := (T.model.committed false).copy; let b := (T.guard.committed true).copy; [(a.1, a.2, 3), (b.1, b.2, 6)]

/-- The outputs are the last transcript, and what clients need. -/
def body (k : Kept) : M (List Reg × OwnPrograms) := do
  let T := k.papers; let A := k.batch.1
  need A.ops.sane "the batch's steps aren't sane"
  let index ← fixed T.root
  let r ← rounds A.works.toArray (fun i => KL.treeOf (T.cards.getD i 0)) A.ops (start T) (roots T ++ index) 0 1 2 (needed A.checks A.ops)
  let own ← ownPrograms (seated T (if T.lists.isEmpty then none else some .empty)) A.checks r.1
  pure (r.2 :: own.kept, own)

def words (l : List ℕ) : ByteArray := (l.flatMap (FlashProve.Compiler.littleEndian 4)).toByteArray
/-- Last, the highest temperature and a word for each score. -/
def sizes (T : Papers) : List ℕ := T.slots :: 16 * KL.volume T.maskShape :: spans T :: (if T.lists.isEmpty then 0 else 1) :: T.hottest ::
  (List.range 42).map (T.scores.testBit · |>.toNat)
/-- For each span, the least entry that a layout may have there. -/
def least (T : Papers) : List ℕ := (List.range T.spans).map fun s => (T.lists.map (·.2.2[s]!)).foldr max 0
end Batch

open Batch in
def batchProgram (k : Kept) : Except String ByteArray := let T := k.papers
  if ∀ l ∈ [sizes T, least T], (Papers.entries (words l)).toList = l then do
    let (code, own) ← compile 11 (body k)
    pack [words (sizes T), words (least T), T.describe.toByteArray, code, own.client, own.opener]
  else throw "a size needs more than 32 bits"
end FV.Low
