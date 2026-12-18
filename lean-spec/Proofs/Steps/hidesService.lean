-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Steps.Separate
import Proofs.Steps.hidesFirst
import Proofs.Steps.hidesWorlds

/-! The nonce of a client's request codes score and bits. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps
open Statements Proofs.Wrapper
variable {P : HolographicProtocol}

def classesOf (r : ClientRequest) : List ℕ := [r.nonce.unpair.1]
def ask (c : ℕ) (r : RequestWithVerdict) : ClientRequest := ⟨r.prompt, r.output, c.pair (Encodable.encode r.verdict)⟩

variable {H : HonestProvers P} (classes : H.scoresToTry = classesOf) {w g}
include classes

theorem score_ask {c} {r : RequestWithVerdict} (ok : P.ValidOutput w (c :: r.prompt) r.output) : H.score w (ask c r) = some c := by
  simp [HonestProvers.score, classes, classesOf, ask, ok]

end Proofs.Steps
