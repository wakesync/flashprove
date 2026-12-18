-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The files that "klv seal" and "klo seal" take, for programs that are given as a term. -/
import KL.EntrySides
import KL.OnceEntry
namespace Readable.Emit
open KL KL.Klv KL.Entry KL.Hash
open Quick.Run (L)
/-- The digest of all that the check of one commitment reads. -/
def pin (k : Kept) (guard : Bool) : Option String := let w := writeKept (k.side guard)
  if readKept w = some (k.side guard) then some (.ofList ((Bridge.hex (L (blake false w))).map (·.toChar))) else none
def filed (k : Kept) (note : String) : Option ByteArray := let a := writeKept k ++ note.toUTF8
  if readKept a = some k ∧ noteOf a = note then some a else none
variable (build : String) (k : Kept) (laid : Bridge.Setup)
def head (x : String) : String := "build " ++ build ++ ", pin " ++ x ++ ", "
def twinHead (x : String) : String := "twin, build " ++ build ++ (if laid.lineup.afar then ", far" else "") ++ ", pins " ++ x ++ " "
/-- **The file of a key**, for this text of spec and parameters. -/
def batchFile (text : String) : Option ByteArray := (pin k false).bind fun x =>
  let note := head build x ++ s!"{label text}, line-up {settings k.papers laid}, whole {wholeOf text}, programs from the text"
  if checked note = label text ∧ farOf note = some laid.lineup.afar then filed k note else none
/-- **The file of its twin.** -/
def twinFile : Option ByteArray := (pin k false).bind fun x => (pin k true).bind fun y =>
  let note := twinHead build laid x ++ (y ++ ", programs from the text, no spec of its own. ")
  if decide ((note.splitOn ", ")[2]? = some "far") = laid.lineup.afar then filed k note else none

variable {build k laid} {a : ByteArray}
attribute [local irreducible] readKept writeKept noteOf Entry.checked farOf Entry.fits Kept.sealedAll sealsPass blake Kept.side label
theorem filed_some {note} (h : filed k note = some a) : readKept a = some k ∧ noteOf a = note := by
  obtain ⟨y, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; exact y
theorem batchFile_some {text} (h : batchFile build k laid text = some a) : readKept a = some k ∧ checked (noteOf a) = label text ∧
    farOf (noteOf a) = some laid.lineup.afar ∧ ∃ x ∈ pin k false, ∃ rest, noteOf a = head build x ++ rest := by
  obtain ⟨x, u, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨y, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨r, n⟩ := filed_some h
  exact ⟨r, n ▸ y.1, n ▸ y.2, x, u, _, n⟩
theorem twinFile_some (h : twinFile build k laid = some a) : readKept a = some k ∧ decide (((noteOf a).splitOn ", ")[2]? = some "far") = laid.lineup.afar ∧
    ∃ x ∈ pin k false, ∃ rest, noteOf a = twinHead build laid x ++ (rest ++ ". ") := by
  obtain ⟨x, u, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨f, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨r, n⟩ := filed_some h
  exact ⟨r, n ▸ f, x, u, y ++ ", programs from the text, no spec of its own", n.trans (by rw [String.append_assoc]; rfl)⟩
/-- The seal adds to the note. -/
theorem sealed_note {digest seals b} (h : sealingAll build digest a seals = some b) : ∃ rest, noteOf b = noteOf a ++ rest := by
  simp only [sealingAll, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, -, _, -, -, ⟨-, v, -⟩, rfl⟩ := h
  exact ⟨_, v.trans (by simp only [onceNote, sealedNote, toString, String.append_assoc]; rfl)⟩
end Readable.Emit
