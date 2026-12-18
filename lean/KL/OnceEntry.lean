-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceEntry.lean: klv seal with the seals of the one-time programs, and klv pair on such texts. -/
import KL.OnceKlv
import KL.EntrySpec
namespace KL.Entry
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The check of the seal of a one-time program, behind its tag. -/
def stampPasses (kinds : Run.Kinds) (h : Half) (A : Ahead × Ahead) (stamp : ByteArray) : Bool :=
  h.part.near.isNone || Seal.checkOnce kinds {} h.part h.data (Public.front A.1.ops) h.indexFrame (stamp.extract 64 stamp.size)
def piece (k : Kept) (guard : Bool) (sealed : ByteArray) : ByteArray := sealed.extract (k.stampStart guard) (k.stampStart guard + (k.half guard).stampLength)
/-- **The checks of all seals.** -/
def sealsPass (k : Kept) (sealed : ByteArray) : Bool := let T := k.papers
  (told "the model's seal" ((some ()).filter fun _ => stampPasses T.kinds T.model k.model (piece k false sealed))).isSome &&
  (told "the safeguard's seal" ((some ()).filter fun _ => stampPasses T.kinds T.guard k.guard (piece k true sealed))).isSome &&
  (told "the batch's seal" ((some ()).filter fun _ => Seal.check T.kinds T.index T.part T.data (Public.front k.batch.1.ops) T.indexFrame (sealed.extract 0 k.ownLength))).isSome
def onceNote (note : String) (k : Kept) : String := let id (h : Half) := h.sealedAs.elim "none" hex
  sealedNote s!"{note}, oindex {id k.papers.model}, gindex {id k.papers.guard}" k
/-- What a note says of the one-time programs' indexes, a line each. -/
def onceLines (note : String) : String := let l := note.splitOn ", "
  "\n".intercalate (["oindex ", "gindex "].map fun a => (l.reverse.take 3).find? (·.startsWith a) |>.getD (a ++ "none"))
variable (build : String) (digest a sealed : ByteArray)
/-- **klv seal**, on the packed seals. -/
def sealingAll : Option ByteArray := let note := noteOf a
  (if fits none build note ∧ L (blake false a) = L digest then readKept a else none).bind fun k => (told "form" (k.sealedAll (L sealed))).bind fun k' =>
    if sealsPass k sealed then let note' := onceNote note k'; let b := writeKept k' ++ note'.toUTF8
      if readKept b = some k' ∧ noteOf b = note' ∧ checked note' = checked note ∧ farOf note' = farOf note ∧ fits none build note' then some b else none else none
attribute [local irreducible] readKept writeKept noteOf checked farOf fits onceNote Kept.sealedAll sealsPass blake in
theorem sealingAll_some {build digest a sealed b} (h : sealingAll build digest a sealed = some b) : L (blake false a) = L digest ∧ ∃ k ∈ readKept a, ∃ k' ∈ k.sealedAll (L sealed), readKept b = some k' ∧ sealsPass k sealed ∧
    checked (noteOf b) = checked (noteOf a) ∧ farOf (noteOf b) = farOf (noteOf a) ∧ fits none build (noteOf b) := by
  simp only [sealingAll, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨k, ⟨x, r⟩, k', s, y, ⟨u, v, w⟩, rfl⟩ := h
  exact ⟨x.2, k, r, k', s, u, y, v.symm ▸ w⟩
/-- **The last test of klv keep**: the file has the form that its seals ask. -/
def sealableAll (a : ByteArray) : Bool := (readKept a).all fun k => (!k.papers.open || (told "form" (k.sealed [])).isSome) && (!k.papers.openOnce || k.papers.open && (told "one-time form" ((some ()).filter fun _ => k.formedOnce)).isSome)
def firstPart : Option Papers := (cutUp a 1 0).head?.bind fun p => (Parse.read Papers (a.extract p.1 p.2)).toOption
/-- The first part of a kept file tells whether it waits for a seal. -/
def waitsAll : Bool := (firstPart a).any fun T => T.open ∨ T.openOnce
/-- Untrusted: the batch's seal, and those of the one-time programs behind their tags. -/
def packSeals (own : ByteArray) (once gonce : Option ByteArray) : ByteArray := (firstPart a).elim own fun T =>
  own ++ once.elim .empty (stamped T.model.indexFrame) ++ gonce.elim .empty (stamped T.guard.indexFrame)
variable (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text : Option String) (tokens : String)
/-- Keep and seal, in one call. The seals are packed by the frames of the kept file. -/
def keptSealedAll (pack : ByteArray → ByteArray) : Option ByteArray := (keep pin src proofs once batch text tokens build).bind fun a => sealingAll build (blake false a) a (pack a)
end KL.Entry
