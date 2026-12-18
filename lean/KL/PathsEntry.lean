-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsEntry.lean: klv seal, and klv pair on texts with an index. -/
import KL.PathsKlv
import KL.EntryName
import KL.SealRun
namespace KL.Entry
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
def sealedNote (note : String) (k : Kept) : String := note ++ ", index " ++ hex (k.papers.sealedAs.getD [])
/-- What a note says of the index. -/
def indexLine (note : String) : String := let last := (note.splitOn ", ").getLastD ""; if last.startsWith "index " then last else "index none"
variable (build : String) (digest a sealed : ByteArray)
/-- The kept file under the seal, if the test passes. -/
def sealingBy (test : Kept → ByteArray → Bool) : Option ByteArray := let note := noteOf a
  (if fits none build note ∧ L (blake false a) = L digest then readKept a else none).bind fun k => (told "form" (k.sealed (L sealed))).bind fun k' =>
    if (told "seal" ((some ()).filter fun _ => test k sealed)).isSome then let note' := sealedNote note k'; let b := writeKept k' ++ note'.toUTF8
      if readKept b = some k' ∧ noteOf b = note' ∧ checked note' = checked note ∧ farOf note' = farOf note ∧ fits none build note' then some b else none else none
/-- **klv seal.** -/
def sealing : Option ByteArray := sealingBy build digest a sealed fun k => let T := k.papers; Seal.check T.kinds T.index T.part T.data (Public.front k.batch.1.ops) T.indexFrame
attribute [local irreducible] readKept writeKept noteOf checked farOf fits sealedNote Kept.sealed Seal.check blake in
theorem sealing_some {build digest a sealed b} (h : sealing build digest a sealed = some b) : L (blake false a) = L digest ∧ ∃ k ∈ readKept a, ∃ k' ∈ k.sealed (L sealed), readKept b = some k' ∧
    Seal.check k.papers.kinds k.papers.index k.papers.part k.papers.data (Public.front k.batch.1.ops) k.papers.indexFrame sealed ∧
    checked (noteOf b) = checked (noteOf a) ∧ farOf (noteOf b) = farOf (noteOf a) ∧ fits none build (noteOf b) := by
  simp only [sealing, sealingBy, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.isSome_iff_exists, Option.filter_eq_some_iff] at h
  obtain ⟨k, ⟨x, r⟩, k', s, ⟨_, -, y⟩, ⟨u, v, w⟩, rfl⟩ := h
  exact ⟨x.2, k, r, k', s, u, y, v.symm ▸ w⟩
/-- **The last test of klv keep**: a file that waits for a seal has the form that a seal asks. -/
def sealable (a : ByteArray) : Bool := (readKept a).all fun k => !k.papers.open || (told "form" (k.sealed [])).isSome
/-- The first part of a kept file tells whether it waits for a seal. -/
def waits : Bool := ((cutUp a 1 0).head?.bind fun p => (Parse.read Papers (a.extract p.1 p.2)).toOption).any (·.open)
end KL.Entry
