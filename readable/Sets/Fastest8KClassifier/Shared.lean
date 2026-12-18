-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest8KClassifier.Texts
import Sets.Fastest.Texts
import Consts.Texts.Shared
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Sets.Fastest8KClassifier.oneModel (i) (h : i < count) : OneModel (lineup i) (Fastest.lineup 0) (terms i) (Fastest.terms 0) (text i) (Fastest.text 0) :=
  ⟨by interval_cases i; all_goals (clear h; kern), (Labelled.model_eq (wholes i h) FastestClassifier.model.1).trans (.trans (by clear * -; kern) (Labelled.model_eq (Fastest.wholes 0 (by decide)) Fastest.model.1).symm)⟩
