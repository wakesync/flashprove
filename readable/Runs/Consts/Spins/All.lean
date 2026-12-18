-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Spins.C0
import Consts.Spins.C1
import Consts.Spins.C2
import Consts.Spins.C3
import Consts.Spins.C4
import Consts.Spins.C5
import Consts.Spins.C6
import Consts.Spins.C7
import Consts.Frames
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open KL
namespace Consts
attribute [local irreducible] spun in
theorem spun_all : ∀ p < 64, spun 8192 rope p := fun p h => by interval_cases p; exacts [spun0, spun1, spun2, spun3, spun4, spun5, spun6, spun7, spun8, spun9, spun10, spun11, spun12, spun13, spun14, spun15, spun16, spun17, spun18, spun19, spun20, spun21, spun22, spun23, spun24, spun25, spun26, spun27, spun28, spun29, spun30, spun31, spun32, spun33, spun34, spun35, spun36, spun37, spun38, spun39, spun40, spun41, spun42, spun43, spun44, spun45, spun46, spun47, spun48, spun49, spun50, spun51, spun52, spun53, spun54, spun55, spun56, spun57, spun58, spun59, spun60, spun61, spun62, spun63]
theorem frames_turn : Floats.frame.turnsOk ∧ Floats.alone.turnsOk ∧ Blend.frame.turnsOk :=
  ⟨turns_ok spun_all (by kern) (by kern), turns_ok spun_all (by kern) (by kern), turns_ok spun_all (by kern) (by kern)⟩
theorem frames_formed : Says.Words.formed Floats.frame ∧ Says.Words.formed Floats.alone ∧ Says.Words.formed Blend.frame :=
  ⟨decide_eq_true ⟨by kern, by kern, frames_turn.1⟩, decide_eq_true ⟨by kern, by kern, frames_turn.2.1⟩, decide_eq_true ⟨by kern, by kern, frames_turn.2.2⟩⟩
end Consts
