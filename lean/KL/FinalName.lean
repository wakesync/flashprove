-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalName.lean: texts and notes tell whether a setup is long bf16 (its ending), and rooms agree. -/
import KL.FinalEntry
import KL.FinalSets
import KL.EntryName
namespace KL.Final
open KL.Klv KL.Main KL.Ends
/-- **On the texts**, the programs read the setup's ending. -/
theorem ending_onTexts {files : PublicFiles} {pin texts statement tokens} (read : files.Read pin texts statement tokens) : Entry.farIn texts = files.ending :=
  (Entry.farIn_eq texts).trans (congrArg (·.lineup.afar) read.read.2)
/-- **Behind one's own keep** the kept file's note takes just the ending of the setup that keep read. Held and split files carry this note (Entry.notes). -/
theorem ending_onKept {pin texts certificates oneTimeNames batchNames statement tokens build kept} (keeps : Entry.keepNamed pin texts certificates oneTimeNames batchNames statement tokens build = some kept) :
    Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept ∧
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ ∀ ending, Entry.endsAs (Entry.noteOf kept) ending ↔ ending = setup.ending :=
  have k := Entry.keepNamed_eq keeps
  let ⟨setup, read, _⟩ := keptAndHeld_eq_executableVerifier k.1; ⟨k.1, setup, read, ending_onTexts read ▸ k.2⟩
/-- A far setup has the settings under which both functions read a safeguard alike (Bridge.guarding_framed, Says.Further.upon_framed). -/
theorem Proof.distant (setup : Setup) (far : setup.ending) : setup.schedules.terms.distant := by
  have k := (Proof.facts setup).2.2.2.2.2; revert k far; unfold PublicFiles.ending Bridge.pair Bridge.pairAt Bridge.Setup.members
  cases setup.layout.lineup <;> rintro ⟨⟩ k; exact (congrArg (·.toManner.distant) (k _ (.head _))).mp ⟨rfl, rfl, rfl⟩
/-- The rooms of a kit have one ending. -/
theorem Rooms.oneEnding {shared} (rooms : Rooms shared) (room other) : (rooms.setup room).ending = (rooms.setup other).ending := (Lineup.core_framed (Rooms.Proof.near rooms room other)).2
end KL.Final
