-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf168K.Texts
import Sets.HiddenBf16.Texts
import Consts.Texts.Shared
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Sets.HiddenBf168K.oneModel (i) (h : i < count) : OneModel (lineup i) (HiddenBf16.lineup 0) (terms i) (HiddenBf16.terms 0) (text i) (HiddenBf16.text 0) :=
  ⟨by interval_cases i; all_goals (clear h; kern), (Labelled.model_eq (wholes i h) HiddenBf16.model.1).trans (.trans (by clear * -; kern) (Labelled.model_eq (HiddenBf16.wholes 0 (by decide)) HiddenBf16.model.1).symm)⟩
