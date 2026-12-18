-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/TieIop/Files.lean: a congruence lemma for stringAt.
-/
import FaceProof.TieIop.Core
import FaceProof.NamedLast

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game MeasureTheory

variable {h : Hash} {H : Log}

theorem stringAt_congr {g g' : _root_.HashCore.Game.Fn} (e : ∀ y, use y = 11 → g y = g' y) (pieces : List Bytes) : stringAt g pieces = stringAt g' pieces :=
  List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
end FlashProve.Compiler
