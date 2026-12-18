-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClassWorkedBack.lean: the way back for a classifier on a model with a shut row. -/
import KL.ClassBack
import KL.ClassWorked
namespace KL.Behind
open Spec Ends Model Bridge
variable {S : Model} {n : ℕ} (ag : S.Agrees) (hp : S.prompted = some n)
include ag hp
theorem backs_worked (whole : S.rows ≤ 32 * S.toBatch.longest) (H : Body.Honest) {b : Branch} (e : (b.Format, b.claim, b.IsRight) = (S.Format, S.claim, S.IsRight)) :
    Backs S (fun _ => True) ⟨b, [], [], {}, [], []⟩ (slack S).claim ((slack S).worked.honest H) :=
  have Z := backs hp whole H e; have Y := backs (S := S.worked) (b := S.worked.branch) hp whole H rfl
  ⟨Z.weaker, Z.weakest, fun w g p r v => (Prod.mk.inj (Prod.mk.inj e).2).2 ▸ ag.valid v ▸ Y.right w g p r v, Y.blind, Z.format, Z.met⟩
end KL.Behind
