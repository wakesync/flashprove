-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of the run up to the delegation. -/
import Direct.Twins.Descent
noncomputable section
namespace Readable
open Direct
def Descent.start (least : ℕ) : Descent := { least }
def Stages.start (spare : ℕ) : Stages := { spare }
def Binary.start : Binary := {}
def QueryState.start : QueryState := {}
twin Descent.start Stages.start Binary.start QueryState.start
variable [Setting] {ω : World} {α β σ τ : Type} [Sem α β] [Sem σ τ]
def runToEnd.V {N} [Monad N] (lift : Direct.V Unit → N Unit) (x : StateT τ N β) (start : τ) (empty : τ → Bool) : N β :=
  x.run start >>= fun p => lift (V.require (empty p.2)) >>= fun _ => pure p.1
theorem runToEnd.den {M N} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N] [MonadSem M N] [MonadLiftT P M] [LiftSem P M]
    {x : StateT σ M α} {y s t e f}
    (a : den ω x y) (b : den ω s t) (d : den ω e f) : den ω (runToEnd x s e) (runToEnd.V (LiftSem.lift P M) y t f) :=
  den_bind (den_run a b) fun _ le _ _ h => den_bind (den_monadLift (den_eq (d _ le _ _ h.2) ▸ den_require)) fun _ le _ _ _ =>
    den_pure (Sem.mono le h.1)
def toDelegation.V (x : StateT Descent.V (StateT Stages.V (StateT Binary.V (StateT QueryState.V (StateT IndexState.V
    (StateT Oracles.V Direct.V))))) β)
    (least spare : ℕ) : StateT IndexState.V (StateT Oracles.V Direct.V) β :=
  runToEnd.V (LiftSem.lift P I) (runToEnd.V (LiftSem.lift P D) (runToEnd.V (LiftSem.lift P B) (runToEnd.V (LiftSem.lift P S) x
    (Descent.start.V least) Descent.empty.V) (Stages.start.V spare) Stages.empty.V) Binary.start.V Binary.empty.V)
    QueryState.start.V QueryState.empty.V
@[den] theorem toDelegation.den {x : F α} {y least spare} (h : den ω x y) :
    den ω (toDelegation x least spare) (toDelegation.V y least spare) :=
  runToEnd.den (runToEnd.den (runToEnd.den (runToEnd.den h (den_app Descent.start.den (den_refl ω least) :) Descent.empty.den)
    (den_app Stages.start.den (den_refl ω spare) :) Stages.empty.den) Binary.start.den Binary.empty.den)
    QueryState.start.den QueryState.empty.den
end Readable
