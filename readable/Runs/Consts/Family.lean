-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the rooms of a set share. -/
import Consts.Roomed
import Consts.Texts.Under
import Direct.Family
namespace Readable
open KL KL.Dsl
theorem texts_alike {s p k k' d c t t'} (a : Dsl.Inputs.whole ⟨s, p, k, d, c⟩ t) (b : Dsl.Inputs.whole ⟨s, p, k', d, c⟩ t') (e : (atKey p k).fields.lookup "commitment" = (atKey p k').fields.lookup "commitment") :
    let parts t := (modelText t, guardText t, (readKey t).toOption.elim "" (commitmentText ·.2.1)); parts t = parts t' := by
  have a := readKey_keyText (ok_of a.1); have b := readKey_keyText (ok_of b.1)
  simp only [modelText_key a, modelText_key b, guardText_key a, guardText_key b, a, b, Except.toOption, Option.elim, commitmentText, Value.field.eq_1, e]
theorem Inputs.Sided.hushes {x : Inputs} {c a b D S} (h : x.Sided c a b D) (U : x.lineup = .ten S) : x.Hushes (_root_.Texts.told c (unfiledAt a b)) :=
  ⟨⟨(h _ (by rw [Inputs.model, U]; rfl)).2.1.2.1, by rw [U]⟩, fun M m => ⟨_, (h M m).2.2⟩⟩
theorem Room.ran {r : Room} {passes K most places first} (e : Readable.key r.inputs passes = .ok K) (t : K.tested r.inputs most places first) (fits : r.inputs.fits) (l : r.Apart) : r.Ran passes K :=
  ⟨⟨e, ⟨_, _, _, t⟩, (Inputs.plain_of fits).twinned fits, l⟩, fits⟩
end Readable
