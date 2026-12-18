-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf168KAlone.Texts
import Sets.Bf16Alone.Texts
import Consts.Texts.Shared
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Sets.Bf168KAlone.oneModel (i) (h : i < count) : OneModel (lineup i) (Bf16Alone.lineup 0) (terms i) (Bf16Alone.terms 0) (text i) (Bf16Alone.text 0) :=
  ⟨by interval_cases i; all_goals (clear h; kern), (Labelled.model_eq (wholes i h) Bf16Alone.model.1).trans (.trans (by clear * -; kern) (Labelled.model_eq (Bf16Alone.wholes 0 (by decide)) Bf16Alone.model.1).symm)⟩
