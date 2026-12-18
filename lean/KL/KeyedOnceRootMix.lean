-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootMix.lean: the service of kits under a root, behind a first step. After KL/KeyedOnceKitsMix. -/
import KL.KeyedOnceRootSystem
import KL.KeyedOnceKitsMix
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {K : Kits} {R : K.Root} {X Drawn : Type} (first : DeterministicOracleAlgorithm X) (P : R.Providers X) (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn)
  (outset : ∀ x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((P.kits x).service model safeguards kit).within (budget kit)).State))
  (more : ∀ x rows safeguards, ((P.kits x).whole budget draw (outset x) (P.weights rows) safeguards).State → RandomizedOracleAlgorithm R.Files)
/-- Root and twins at the value that the kits hold. -/
def moreBehind (rows : R.Rows) (safeguards : K.Safeguards) (state : ((Kits.Provider.behind first P.kits).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (P.weights rows) safeguards).State) :
    RandomizedOracleAlgorithm R.Files := let x := (state.1 0).2.1
  if same : ∀ kit, (state.1 kit).2.1 = x then more x rows safeguards (fun kit => ((state.1 kit).1, same kit ▸ (state.1 kit).2.2), state.2)
  else ((P.kits x).whole budget draw (outset x) (P.weights rows) safeguards).start.bind fun a => more x rows safeguards a.2.2
variable {first P budget draw outset more}
theorem more_behind (x rows safeguards) (σ : ((P.kits x).whole budget draw (outset x) (P.weights rows) safeguards).State) :
    moreBehind first P budget draw outset more rows safeguards (fun kit => ((σ.1 kit).1, ⟨x, (σ.1 kit).2⟩), σ.2) = more x rows safeguards σ := dif_pos fun _ => rfl
theorem start_behind (rows safeguards h) : (((P.behind first).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) rows safeguards).start.run h) =
    (first.asExperimentStep.run h).bind fun x => (((P.at x).whole budget draw (outset x) (more x) rows safeguards).start.run h).map fun y => (y.1, y.2.1, fun kit => ((y.2.2.1 kit).1, ⟨x, (y.2.2.1 kit).2⟩), y.2.2.2) := by
  refine (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (Kits.start_behind (first := first) (provider := P.kits) (P.weights rows) safeguards h)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun x => ?_))))
  refine (PMF.bind_map ..).trans (.trans ?_ ((congrArg (PMF.map _) (Ride.run_bind ..)).trans (PMF.map_bind ..)).symm)
  refine congrArg _ (funext fun y => ?_)
  refine (Ride.run_map ..).trans (.trans ?_ ((congrArg (PMF.map _) (Ride.run_map ..)).trans (PMF.map_comp ..)).symm)
  exact congrArg (fun a => PMF.map _ (RandomizedOracleAlgorithm.run h a)) (more_behind ..)
theorem starts_behind (each : ∀ x, Starts (P.at x) budget draw (outset x) (more x)) :
    Starts (P.behind first) budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) := fun w s h => by
  have k := congrArg (PMF.map fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.1, (fun kit => ((y.2.2.2.2.1 kit).1, ⟨first.evaluate h, (y.2.2.2.2.1 kit).2⟩) :
    ∀ kit, (((Kits.Provider.behind first P.kits).service (P.weights w) s kit).within (budget kit)).State), y.2.2.2.2.2)) (each (first.evaluate h) w s h)
  dsimp only; rw [start_behind]
  simp only [Providers.behind, Providers.at, Kits.Provider.behind, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_comp, PMF.bind_bind, PMF.map_bind] at k ⊢
  exact (PMF.map_comp ..).trans k
/-- Each run is the first step and then a run at its value. -/
theorem real_behind (rows safeguards) : Mix.Real first.asExperimentStep ((P.behind first).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) rows safeguards)
    fun x => (P.at x).whole budget draw (outset x) (more x) rows safeguards := by
  let model := P.weights rows
  have up {x} (σ : ∀ kit, (((P.kits x).service model safeguards kit).within (budget kit)).State) (i a) : Function.update (β := fun kit => (((Kits.Provider.behind first P.kits).service model safeguards kit).within (budget kit)).State)
      (fun kit => ((σ kit).1, ⟨x, (σ kit).2⟩)) i (a.1, ⟨x, a.2⟩) = fun kit => ((Function.update σ i a kit).1, ⟨x, (Function.update σ i a kit).2⟩) := funext fun j => by
    by_cases e : j = i
    · subst e; simp only [Function.update_self]
    · simp only [Function.update_of_ne e]
  refine Mix.real_of (fun x σ => (fun kit => ((σ.1 kit).1, ⟨x, (σ.1 kit).2⟩), σ.2)) (start_behind rows safeguards) (fun h x σ m l => ?_) fun h x σ i a => ?_
  · obtain ⟨kit, m⟩ := m
    simp only [Provider.whole, Service.also, Providers.behind, Providers.at, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind, Ride.run_bind]
    split; swap
    · simp only [pure, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map]; exact congrArg (fun z => PMF.pure (_, _, z, _)) (up σ.1 kit (_, _))
    cases m <;> simp only [bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> exact congrArg _ (funext fun _ => congrArg (fun z => PMF.pure (_, _, z, _)) (up σ.1 kit (_, _)))
  · simp only [Provider.whole, Service.also, Providers.behind, Providers.at, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind]
    obtain _ | kit := σ.2[i]?; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, Ride.run_bind]
    cases batchAt (σ.1 kit).1 _ <;> simp only [Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    · exact congrArg (fun z => PMF.pure (_, z, _)) (up σ.1 kit (_, _))
    · exact congrArg _ (funext fun y => congrArg (fun z => PMF.pure (_, z, _)) (up σ.1 kit ((σ.1 kit).1, y.2)))
end KL.Keyed.Kits.Root
