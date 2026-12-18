-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceKlv.lean: a kept file under the seals of its one-time programs and of its batch. -/
import KL.PathsKlv
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The steps of an attempt under a seal. -/
def Half.keyed (h : Half) (n rows : ℕ) (sealed : Bytes) (A : Ahead × Ahead) (b : Bool) : Option Ahead :=
  (Public.keyed n rows (answersIn rows sealed) (pick A b).ops).map fun ops => Klv.cut (h.need false b) [] { pick A b with ops }
/-- The public leaves that proof and link read. -/
def Half.reads (h : Half) (A link : Ahead × Ahead) : List ℕ := [false, true].flatMap fun b => (trim (h.need false b) (pick A b).ops).2.ids.toList ++ (trim (h.need true b) (pick link b).ops).2.ids.toList
def Half.fit (h : Half) (A : Ahead × Ahead) : Bool := Public.fitOnce A.1.ops A.2.ops (h.ends false false) (h.ends false true) h.part.book.base h.part.near
/-- **A one-time program under a tag and a seal.** The tag follows the first bytes, the steps open the index, and files that no step reads go. -/
def Half.sealed (h : Half) (A link : Ahead × Ahead) (stamp : Bytes) : Option (Half × Ahead × Ahead) := match h.part.near with
  | none => some (h, A)
  | some x => let sealed := stamp.drop 64
    if h.fit A ∧ stamp.take 64 = sealId h.indexFrame sealed ++ (sealed.drop 32).take 32 then
      (h.keyed x.2.n x.1 sealed A false).bind fun a => (if A.2 = A.1 ∧ h.ties.2.isNone then some a else h.keyed x.2.n x.1 sealed A true).map fun b => let read := Std.HashSet.ofList (h.reads (a, b) link)
        ({ h with bound := h.bound ++ stamp.take 64, root := some (x.2.n, x.1, sealed.take 32), data := h.data.filter (read.contains ·.1) }, a, b)
    else none
def Half.stampLength (h : Half) : ℕ := h.part.near.elim 0 (128 + 32 * ·.1)
/-- It has an index and no seal. -/
def Half.open (h : Half) : Bool := h.root = none ∧ h.part.near.isSome
/-- The ID of the index under whose seal it lies. -/
def Half.sealedAs (h : Half) : Option Bytes := h.root.map fun _ => (h.bound.drop (h.bound.length - 64)).take 32
namespace Kept
variable (k : Kept)
/-- The lengths of the batch's seal, and of tag and seal of the one-time programs. -/
def ownLength : ℕ := 64 + 32 * ((Public.sizes (Public.front k.batch.1.ops)).getD (0, 0, 0)).2.2
def stampStart (guard : Bool) : ℕ := k.ownLength + bif guard then k.papers.model.stampLength else 0
def half (guard : Bool) : Half := bif guard then k.papers.guard else k.papers.model
def stamp (guard : Bool) (sealed : Bytes) : Bytes := (sealed.drop (k.stampStart guard)).take (k.half guard).stampLength
/-- The safeguard's program reads nothing of the string. -/
def unfed : Bool := ∀ i ∈ k.papers.guard.part.book.base, i ∉ k.papers.index.made.map (·.1)
/-- The indexes have frames of their own. -/
def apart : Bool := let T := k.papers
  ((∀ guard, (k.half guard).part.near.isSome) → T.model.indexFrame ≠ T.guard.indexFrame) ∧ ∀ guard, (k.half guard).part.near.isSome → (k.half guard).indexFrame ≠ T.indexFrame
/-- **Both one-time programs under their stamps.** -/
def sealedOnce (x y : Bytes) : Option Kept := let T := k.papers
  if k.unfed ∧ k.apart then (T.model.sealed k.model k.link x).bind fun a => (T.guard.sealed k.guard k.guardLink y).map fun b =>
    { k with papers := { T with model := a.1, guard := b.1 }, model := a.2, guard := b.2 } else none
/-- **All programs under the packed seals.** -/
def sealedAll (sealed : Bytes) : Option Kept :=
  if sealed.length = k.stampStart true + k.papers.guard.stampLength then (k.sealed (sealed.take k.ownLength)).bind (·.sealedOnce (k.stamp false sealed) (k.stamp true sealed)) else none
/-- The form that the seals of the one-time programs ask. -/
def formedOnce : Bool := (k.unfed ∧ k.apart) ∧ (k.papers.model.part.near.isSome → k.papers.model.fit k.model) ∧ (k.papers.guard.part.near.isSome → k.papers.guard.fit k.guard)
end Kept
/-- Untrusted: a seal behind its tag. -/
def stamped (frame : Bytes) (sealed : ByteArray) : ByteArray := (sealId frame (L sealed)).toByteArray ++ sealed.extract 32 64 ++ sealed
/-- A one-time program waits for its seal. -/
def Papers.openOnce (T : Papers) : Bool := T.model.open ∨ T.guard.open
/-- **Files that wait for any seal are refused.** -/
def shutAll (o : Option (Kept × Option (Link ℕ × Link ℕ))) := shut (o.filter (!·.1.papers.openOnce))
end KL.Klv
