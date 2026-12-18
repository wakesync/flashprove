-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsKlv.lean: a kept file under a seal, and the programs that open the index under its root. -/
import KL.KlvThin
import KL.PathsTest
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
def sealId (frame sealed : Bytes) : Bytes := hashL (blake true) (tagged 7 (frame ++ hashL (blake true) (tagged 9 sealed)))
def pointsIn (tag : Bytes) : Datum := .dense #[number ((tag.drop 32).take 16), number ((tag.drop 48).take 16)]
/-- The tag follows the first bytes and gives the points. The root lies under the word's number. -/
def Papers.sealed (T : Papers) (tag root : Bytes) (n rows : ℕ) : Papers :=
  { T with describe := T.describe ++ tag, data := (indexZ, pointsIn tag) :: (indexWord, .pick #[n, rows, number root]) :: T.data }
def keyedAhead (n rows : ℕ) (sealed : Bytes) (A : Ahead) : Option Ahead := (Public.keyed n rows (answersIn rows sealed) A.ops).map fun ops => cut (Need.all {} (bodies A.checks)) A.checks { A with ops }
def Kept.sealed (k : Kept) (sealed : Bytes) : Option Kept := let T := k.papers
  (Public.sizes (Public.front k.batch.1.ops)).bind fun q => if Public.fit k.batch.1.ops k.batch.2.ops k.batch.1.checks k.batch.2.checks T.part.book.base (T.lists.map (·.1)) ∧ indexZ ∉ T.lists.map (·.1) ∧ indexZ ∉ T.index.made.map (·.1) ∧ T.part.data.lookup indexZ = some [1] ∧ T.part.data.lookup indexWord = none ∧ dom ∉ T.part.book.base then
    (keyedAhead q.1 q.2.2 sealed k.batch.1).bind fun a => (if k.batch.2 = k.batch.1 then some a else keyedAhead q.1 q.2.2 sealed k.batch.2).map fun b =>
      { k with papers := T.sealed (sealId T.indexFrame sealed ++ (sealed.drop 32).take 32) (sealed.take 32) q.1 q.2.2, batch := (a, b) } else none
def Papers.root (T : Papers) : List (ℕ × TreeShape × Bytes) := match T.data.lookup indexWord with
  | some (.pick l) => [(indexWord, indexShape (l.getD 0 0) (l.getD 1 0), littleEndian 32 (l.getD 2 0))]
  | _ => []
def Papers.rooted (T : Papers) (heads : Link ℕ × Link ℕ) : Link ℕ × Link ℕ := (heads.1, { heads.2 with roots := heads.2.roots ++ T.root })
/-- The ID of the index under whose seal the texts lie. -/
def Papers.sealedAs (T : Papers) : Option Bytes := if T.root = [] then none else some ((T.describe.drop (T.describe.length - 64)).take 32)
/-- The texts have an index and no seal. -/
def Papers.open (T : Papers) : Bool := T.root = [] ∧ (T.part.data.lookup indexZ).isSome
/-- **Files that wait for a seal are refused.** -/
def shut (o : Option (Kept × Option (Link ℕ × Link ℕ))) := o.filter (!·.1.papers.open)
def shutHeld (o : Option Thin) := o.filter (!·.papers.open)
variable [SlotsRead] (log : Bool)
/-- **The programs with the root of the index**, on a kept file and on a held one. -/
def onSealed (o : Option (Kept × Option (Link ℕ × Link ℕ))) := onOpened log (o.map fun q => (q.1, q.2.map q.1.papers.rooted))
def onSealedHeld (o : Option Thin) := onHeld log (o.map fun t => { t with heads := t.papers.rooted t.heads })
end KL.Klv
