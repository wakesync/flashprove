-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShownGives.lean: lemmas in the older game of a service (KL/FinalOlder). The game with files shown later gives that of 5. -/
import KL.LaterGives
namespace KL.Final
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Later
/-- **The later game gives that of 5**, with a simulator of its own, which is told numbers and leaks of the colluding clients with the batch; their showings count among the asks. -/
theorem laterGivesAtOnce {I : Interface} [Inhabited I.Package] {N B C : Type} {simulator : ServiceSimulator I.later N (B ⊕ Option (ClientRequest × C))} {service : Service I} {now bitCheck own limits error parts most}
    (hides : ZeroKnowledgeLater simulator service now bitCheck own limits error) (few : ∀ mode requests, limits.admits mode requests → requests.length ≤ most) (room : parts + limits.batches * most ≤ limits.parts) :
    ZeroKnowledgeBy ((atOnce simulator).extend (Star.same I).remembering) service (fun batch => PMF.pure ((now batch, (Later.marked batch).map fun member => (member.2, own batch member.1.1)), bitCheck batch)) { limits with parts } error :=
  givesAtOnce hides few room
end KL.Final
