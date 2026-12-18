-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecKeyed.lean: the spec behind a kept file. -/
import KL.FinalSpec
import KL.FinalKeyed
import KL.FinalKeptAs
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve VerifiableInference
open Dsl (Inputs)
/-- **A file that klv kept with a spec** is kept at a setup that is tied to these texts. -/
theorem keptWithSpec {pin texts certificates oneTimeNames batchNames text tokens build spec parameters kept}
    (keeps : Entry.keepSpecified pin texts certificates oneTimeNames batchNames text tokens build spec parameters = some kept) :
    Entry.keep pin texts certificates oneTimeNames batchNames (some text) tokens build = some kept ∧
    ∃ inputs : Inputs, inputs.Prepared spec parameters ∧
      ∀ setup : Setup, setup.Read pin texts (some text) tokens → inputs.Ties setup.schedules setup.layout text := by
  obtain ⟨⟨inputs, tied⟩, k⟩ := Entry.keepSpecified_eq keeps; replace k := (Entry.keepNamed_eq k).1
  obtain ⟨setup, read, -⟩ := keep_givesSetup k
  exact ⟨k, inputs, (tiedKey_ties setup read tied).2, fun s r => (tiedKey_ties s r tied).1⟩
/-- **A text that klv pair takes** beside a kept file is the one that was kept, short of a collision. -/
theorem noteNamesTheSpec {note build text text'} (kept : Entry.checked note = Entry.label (some text)) (taken : Entry.fits (some text') build note) :
    Says.digest text.toUTF8.toList = Says.digest text'.toUTF8.toList :=
  Entry.label_inj (kept.symm.trans ((of_decide_eq_true taken).2.resolve_right nofun))
end KL.Final
