-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Tried0
import Consts.Class.Tried1
import Consts.Class.Tried2
import Consts.Class.Tried3
/- The classes' cells suit their frames. -/
open KL KL.Ints
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts.Class
theorem weights_16 : Consts.exp16.weights = weights16 := by swift
theorem tried_at (c : Cells) : c.tried = (List.range (2 ^ c.size)).all (triedAt c) ∧ (bare c).tried = c.tried ∧ (bare c).weights = c.weights := ⟨rfl, rfl, rfl⟩
attribute [local irreducible] Cells.tried Cells.weights List.all List.range List.range' triedAt Consts.exp16 weights16
theorem tried_16 : Consts.exp16.tried := by
  rw [(tried_at _).1, show 2 ^ Consts.exp16.size = 128 * 32 by kern]; refine all_parts fun j h => ?_
  interval_cases j; exacts [tried0, tried1, tried2, tried3, tried4, tried5, tried6, tried7, tried8, tried9, tried10, tried11, tried12, tried13, tried14, tried15, tried16, tried17, tried18, tried19, tried20, tried21, tried22, tried23, tried24, tried25, tried26, tried27, tried28, tried29, tried30, tried31]
noncomputable def tried (c : Cells) : Bool := bare c = Consts.exp16 || c.tried
@[swift] theorem tried_eq : @Cells.tried = @tried := funext fun c => by
  unfold tried; by_cases h : bare c = Consts.exp16; exacts [by rw [← (tried_at c).2.1, h, tried_16, Bool.or_true], by rw [decide_eq_false h, Bool.false_or]]
noncomputable def weights (c : Cells) : List ℤ := if bare c = Consts.exp16 then weights16 else c.weights
@[swift] theorem weights_eq : @Cells.weights = @weights := funext fun c => by unfold weights; split; exacts [by rw [← (tried_at c).2.2, ‹bare c = _›, weights_16], rfl]
#copy Reach.Int.fair
theorem suits : ∀ b, @Llama.suits ⟨b⟩ (Ints.exp16 17 true) = true | true => by swift | false => by swift
theorem fair : Reach.Int.fair (Ints.exp16 17 true) = true := by swift
end Consts.Class
