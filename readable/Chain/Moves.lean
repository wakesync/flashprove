-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Both grounds have moves with their points. -/
import Chain.Held
import Direct.HonestFloor
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable [Setting]
theorem moves_ground {γ w A} : @Moves _ strictWalk (Ground γ w A) := fun {_ _ r _ y} _ ⟨_, h⟩ => wp_fromP (wp_ghost (wp_mono
  (h.2.1.spec (Sumcheck.spec_move (y · · γ.θ)) (r γ.θ)) fun _ _ ⟨_, _, _, _, ⟨_, _, x⟩, k⟩ => ⟨x, .next h (by beta_reduce; rwa [totals_eq, rests_eq x])⟩))
attribute [-instance] Readable.Direct.decoded
theorem moves_firm {A : Aim} {a light y} : @Moves _ A.walk (Firm a light y) := fun _ h => letI := A.judge
  A.walk.mono h.operands fun _ _ q => q.1.serves (serves_move fun g g' e n _ i _ l _ => congrFun ((q.2 n i).2 g g' e) l)
    fun _ _ _ _ _ _ _ f => ⟨fun _ => f.2.1.light, _, fun _ _ _ _ _ _ => by
      simp only [(q.2 _ _).1, ← totals_eq, ← rests_eq f.2.2.2]; exact add_right_comm .., fun k => ⟨f.2.2.2, k⟩⟩
end Readable.Chain
