-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RecastAfter

/-! Zero knowledge carries over to files that are written anew after a first step. -/

noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Recast
open FlashProve FlashProve.Compiler Ride
variable {I : Interface} {M P F X A B : Type} (R : X → Recast I M P F) (one : X)
variable {R one} {same : ∀ x, (R x).back = (R one).back} {a b : ℕ}
theorem each_asks (few : ∀ x, (R x).Asks a b) : (each R one same).Asks a b := ⟨fun _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((few _).1 ..), fun _ _ _ => (few _).2 ..⟩
/-- **Zero knowledge carries over**, as in hides. -/
theorem hidesAfter [Inhabited I.Package] {first : RandomizedOracleAlgorithm X} {s : X → Service I} {sim : ServiceSimulator (I.also X) A B} {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} {leak : Batch I.Mode → PMF (A × B)} {told error}
    (parts : ∀ x, (R x).part = (R one).part) (keeps : ∀ x k m l, admits m l → limits.admits ((R x).mode k m) l) (blind : ∀ x k (y : Batch M), leak ⟨(R x).mode k y.mode, y.members⟩ = told y) (few : ∀ x, (R x).Asks a b)
    (zk : ZeroKnowledgeBy sim (Service.after first s) leak { limits with queries := limits.queries + limits.batches * b + a } error) :
    ZeroKnowledgeBy (I := (I.as M P F).also X) ((each R one same).simulator sim) (Service.after first fun x => (s x).recast (R x)) told { limits with admits } error := by
  have k := hides (I := I.also X) (R := each R one same) (limits := limits) (admits := admits) (fun k => keeps k.1 k.2) (fun k => blind k.1 k.2) (each_asks few) zk
  refine add_zero error ▸ Extending.nearServiceHides (world := ((Service.after first s).recast (each R one same)).world) (Drawn.near_of_alike (A := (Service.after (I := I.as M P F) first fun x => (s x).recast (R x)).world) (B := ((Service.after first s).recast (each R one same)).world)
    (fun h => ⟨fun (x : Σ x, ((s x).recast (R x)).State) y => y = (⟨x.1, x.2.1⟩, x.2.2.1, ⟨x.1, x.2.2.2⟩), fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩) 0) (k · |>.1) (k · |>.2)
  · simp only [World.at, Service.world, Service.recast, Service.after, each, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
    erw [evaluate_bind]; exact next _ _ _ _ rfl
  · rintro x _ y U G rfl next; exact (PMF.pure_bind ..).trans ((next _ _ _ rfl).trans (PMF.pure_bind ..).symm)
  · rintro ⟨x, k, l, σ⟩ _ ⟨m, members⟩ U G - rfl next
    simp only [World.at, Service.world, Service.recast, Service.after, each, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    exact congrArg _ (funext fun z => next _ _ _ rfl)
  · rintro ⟨x, k, l, σ⟩ _ i y U G rfl next
    simp only [World.at, Service.world, Service.recast, Service.after, each, bind, pure, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, parts x]
    exact congrArg _ (funext fun z => next _ _ _ rfl)
end VerifiableInference.Recast
