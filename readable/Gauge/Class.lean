-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of a class's programs. -/
import Gauge.Model
import Gauge.Stage
import Run.Buckets
import Protocol.Hiding.ClassProof
set_option linter.unusedSectionVars false
namespace Readable.Gauge
section
def Descent.start (least : ℕ) : Descent := { least }
def Stages.start (spare : ℕ) : Stages := { spare }
def Binary.start : Binary := {}
def QueryState.start : QueryState := {}
twinG Descent.start Stages.start Binary.start QueryState.start
variable [Setting] {ω : World} {α β σ τ : Type} [Sem α β] [Sem σ τ]
def runToEnd.V {N} [Monad N] (lift : Gauge.V Unit → N Unit) (x : StateT τ N β) (start : τ) (empty : τ → Bool) : N β :=
  x.run start >>= fun p => lift (V.require (empty p.2)) >>= fun _ => pure p.1
theorem runToEnd.den {M N} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N] [MonadSem M N] [MonadLiftT P M] [LiftSem P M]
    {x : StateT σ M α} {y s t e f}
    (a : den ω x y) (b : den ω s t) (d : den ω e f) : den ω (runToEnd x s e) (runToEnd.V (LiftSem.lift P M) y t f) :=
  den_bind (den_run a b) fun _ le _ _ h => den_bind (den_monadLift (den_eq (d _ le _ _ h.2) ▸ den_require)) fun _ le _ _ _ =>
    den_pure (Sem.mono le h.1)
def toDelegation.V (x : StateT Descent.V (StateT Stages.V (StateT Binary.V (StateT QueryState.V (StateT IndexState.V
    (StateT Oracles.V Gauge.V))))) β)
    (least spare : ℕ) : StateT IndexState.V (StateT Oracles.V Gauge.V) β :=
  runToEnd.V (LiftSem.lift P I) (runToEnd.V (LiftSem.lift P D) (runToEnd.V (LiftSem.lift P B) (runToEnd.V (LiftSem.lift P S) x
    (Descent.start.V least) Descent.empty.V) (Stages.start.V spare) Stages.empty.V) Binary.start.V Binary.empty.V)
    QueryState.start.V QueryState.empty.V
@[denG] theorem toDelegation.den {x : F α} {y least spare} (h : den ω x y) :
    den ω (toDelegation x least spare) (toDelegation.V y least spare) :=
  runToEnd.den (runToEnd.den (runToEnd.den (runToEnd.den h (den_app Descent.start.den (den_refl ω least) :) Descent.empty.den)
    (den_app Stages.start.den (den_refl ω spare) :) Stages.empty.den) Binary.start.den Binary.empty.den)
    QueryState.start.den QueryState.empty.den
end
open Readable.Model Readable.Menu
instance : Plain Menu.Class := {}
twin_pageG Protocol.ForProofs.Order
twinG Kernel.gatherLarge Kernel.pairLarge Kernel.groupLarge Kernel.descendLarge Kernel.roundLarge Kernel.endLarge Kernel.byRounds
@[denG] theorem den_byRounds [Setting] {ω} : den ω closeLarge Kernel.byRounds.V := den_of_eq Kernel.inRounds Kernel.byRounds.den
@[denG] theorem den_inBuckets [Setting] {ω α β} [Sem α β] {f : α → ℕ} {g k n l m} (h : den ω f g) (u : den ω l m) :
    den ω (Kernel.inBuckets f k n l) (Kernel.inBuckets g k n m) := by rw [Kernel.inBuckets_eq, Kernel.inBuckets_eq]; twinG
twinG Kernel.closeSorted
@[denG] theorem den_closeSorted [Setting] {ω n} : den ω (closeQueries n) (Kernel.closeSorted.V n) := by
  rw [show closeQueries n = Kernel.closeSorted n from congrFun Kernel.sorted n]; twinG
twin_pageG Protocol.Batch
twin_pageG Protocol.Long.Batch
twin_pageG Protocol.Hiding.Far.Ends
@[denG] theorem den_bindLeft [Setting] {ω α β α' β'} [Sem α β] [Sem α' β'] {f : α → P α'} {g x y} (h : den ω f g) (k : den ω x y) : den ω (f =<< x) (y >>= g) := den_bind k h
twin_pageG Protocol.Hiding.Batch
twin_pageG Protocol.CommitProof
twin_pageG Protocol.Hiding.Tests
twin_pageG Protocol.Hiding.ClassProof
variable [Setting] {K : Menu.Class} {Y : Shapes} {file : ℕ} {choices : Choices} {e : State} {why : String}
  (plain : Setting.parameters.advice = false ∧ Setting.parameters.share ≠ 0)
include plain
/-- **Programs of a class**, at any parameters. -/
theorem batch_passes {work} (ran : (Menu.Class.batch.V K Y work file).run { choices } = .ok () e)
    (stop : Text.expand ⟨Setting.parameters, (K.batch Y work file).run⟩ choices = .error why) : why ∉ tests := passes (fun _ => by twinG) plain ran stop
theorem commitProof_passes {lines} (ran : (Menu.Class.commitProof.V K Y lines file).run { choices } = .ok () e)
    (stop : Text.expand ⟨Setting.parameters, (K.commitProof Y lines file).run⟩ choices = .error why) : why ∉ tests := passes (fun _ => by twinG) plain ran stop
end Readable.Gauge
