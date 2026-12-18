-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ReadHybridCurves
import Proofs.Facts.TablesKit
import Proofs.Goals.EvalLosses

open Statements KL.Eval KL.Says Proofs.Facts

theorem Proved.scanDecays : delta% Statements.Goal.scanDecays := by
  intro passes E
  have T := tested passes
  refine ⟨shortens T.shorter, fun far f w δ ℓ j t p le => ?_⟩
  let k (i : ℕ) : KL.Super.Token := ⟨w i, δ i, ℓ i⟩
  cases far
  · have e := Hybrid.walk_near f k
    have := walks (walk_of T.walk) f k j t p le
    simp only [k] at e
    simp only [e, Hybrid.reads_near, Hybrid.gain_val, Bool.false_eq_true, if_false, div_one]; exact this
  have e := Hybrid.walk_far f k
  have := (Menu.Distant.lowered (Menu.Distant.low_of T.far) T.walk).2 f k j t p le
  simp only [k] at e
  simp only [e, Hybrid.reads_far, Hybrid.gain_val, if_true]; exact this
