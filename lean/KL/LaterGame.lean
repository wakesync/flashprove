-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterGame.lean: zero knowledge when clients show their files later, and the simulator that makes a client's files only then. Definitions. -/
import KL.StarShow
set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace VerifiableInference
variable {I : Interface} {Mode Ask A B N C : Type}
/-- A batch shows its file alone. An ask is one of before, or the number of a request in the batch, which gets that request and its package. -/
abbrev Interface.later (I : Interface) : Interface := { I with Package := Unit, Ask := I.Ask ⊕ ℕ, Part := I.Part ⊕ ClientRequest × I.Package }
/-- The same service; the clients keep their packages until they are asked. -/
def Service.later (service : Service I) : Service I.later where
  State := service.State × List (List (ClientRequest × I.Package))
  start := service.start.bind fun x => .done (x.1, x.2.1, x.2.2, [])
  batch state mode requests := (service.batch state.1 mode requests).bind fun x => .done (x.1, fun _ => (), x.2.2, state.2 ++ [requests.zipIdx.map fun request => (request.1, x.2.1 request.2)])
  part state batch
    | .inl ask => (service.part state.1 batch ask).bind fun x => .done (x.1.map .inl, x.2, state.2)
    | .inr number => .done ((state.2[batch]?.bind (·[number]?)).map .inr, state)
/-- What an ask tells: that of before, or the request of this number with what its client learns. -/
def Batch.toldAt (batch : Batch Mode) (bitCheck : Batch Mode → B) (own : Batch Mode → ClientRequest → C) : Ask ⊕ ℕ → B ⊕ Option (ClientRequest × C)
  | .inl _ => .inl (bitCheck batch)
  | .inr number => .inr (batch.members[number]?.map fun member => (member.1, own batch member.1))
/-- The simulator gets no request with a batch, and with an ask only what this ask tells. -/
def ServiceSimulator.byAsk (simulator : ServiceSimulator I A B) : ServiceSimulator I A (I.Ask → B) :=
  { simulator with batch state mode _ := simulator.batch state mode [], part state batch ask told := simulator.part state batch ask (told ask) }
/-- **Zero knowledge when clients show their files at any later time.** "now" is told with a batch, "bit check" with an ask of before, a request and "own" when its client shows. -/
def ZeroKnowledgeLater (simulator : ServiceSimulator I.later N (B ⊕ Option (ClientRequest × C))) (service : Service I)
    (now : Batch I.Mode → N) (bitCheck : Batch I.Mode → B) (own : Batch I.Mode → ClientRequest → C) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ZeroKnowledgeBy simulator.byAsk service.later (fun batch => PMF.pure (now batch, batch.toldAt bitCheck own)) limits error

/-- A simulator's batch in two steps: the file, and for each number a law of the package with hash values to set. -/
structure Opening (below : ServiceSimulator I A B) (N C : Type) where
  Mark : Type
  draft : below.State → I.Mode → N → PMF (I.BatchFile × (ℕ → ClientRequest × C → PMF (I.Package × Mark)) × below.State)
  lay : below.State → Mark → below.State
variable {below : ServiceSimulator I A B} (O : Opening below N C)
/-- It makes a package at the first ask and keeps it. -/
def Opening.late : ServiceSimulator I.later N (B ⊕ Option (ClientRequest × C)) where
  State := below.State × List (ℕ → ClientRequest × C → PMF (I.Package × O.Mark)) × (ℕ × ℕ → Option I.Package)
  start count := (below.start count).map fun x => (x.1, x.2.1, x.2.2, [], fun _ => none)
  query state input := (below.query state.1 input).map fun x => (x.1, x.2, state.2)
  batch state mode _ now := (O.draft state.1 mode now).map fun x => (x.1, fun _ => (), x.2.2, state.2.1 ++ [x.2.1], state.2.2)
  part state batch
    | .inl ask, .inl told => (below.part state.1 batch ask told).map fun x => (x.1.map .inl, x.2, state.2)
    | .inr number, .inr (some told) => (state.2.2 (batch, number)).elim (state.2.1[batch]?.elim (PMF.pure (none, state)) fun seat => (seat number told).map fun x =>
        (some (.inr (told.1, x.1)), O.lay state.1 x.2, state.2.1, Function.update state.2.2 (batch, number) x.1)) fun package => PMF.pure (some (.inr (told.1, package)), state)
    | _, _ => PMF.pure (none, state)
/-- **The simulator**; an input that was asked keeps its answer. -/
def Opening.simulator : ServiceSimulator I.later N (B ⊕ Option (ClientRequest × C)) := O.late.extend (FlashProve.Compiler.Star.same _).remembering
end VerifiableInference
