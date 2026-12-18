-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Wrapper.Congruence

/-! A service whose batches show what another service gives for a fixed batch and its bit check. -/

noncomputable section
open scoped ENNReal
namespace Proofs.Alone
open Statements Proofs.Wrapper
variable {I : Interface} {File : Type} (b : Batch I.Mode) (make : Shown I → Option I.Answer → File)

abbrev outer (I : Interface) (File : Type) : Interface := ⟨Unit, I.Published, File, Unit, Unit, Unit⟩

variable [Inhabited I.Ask]

@[reducible] def bundle (V : World PMF I) : World PMF (outer I File) where
  State := V.State × ℕ
  start := V.start.map fun x => (x.1, x.2.1, x.2.2, 0)
  draw := V.draw
  query s i := (V.query s.1 i).map fun x => (x.1, x.2, s.2)
  batch s _ := (V.batch s.1 b).bind fun x => (V.ask x.2 s.2 default).map fun y => (((), make x.1 y.1, []), y.2, s.2 + 1)
  ask s _ _ := PMF.pure (none, s)

def seen (v : ServiceView I) : ServiceView (outer I File) :=
  ⟨v.commitment, v.published, List.zipWith (fun s a => ((), make s a.2.2, [])) v.batches v.asks, [], v.trace, v.randomSamples⟩

/-- The adversary bit checks each batch at once. -/
def inner : Adversary (outer I File) → (remaining count : ℕ) → Adversary I
  | .stop, _, _ => .stop
  | .query i next, n, k => .query i fun x => inner (next x) n k
  | .sample m next, n, k => .sample m fun x => inner (next x) n k
  | .nextBatch _, 0, _ => .stop
  | .nextBatch next, n + 1, k => .nextBatch fun s => .ask k default fun e => inner (next ((), make s e, [])) n (k + 1)
  | .ask .., _, _ => .stop

theorem inner_bounded (a : Adversary (outer I File)) : ∀ q c n k r, a.Bounded q 0 c → n ≤ r → (inner make a n k).Bounded q r k := by
  induction a with
  | stop => intros; trivial
  | query i next ih => exact fun q c n k r h le => ⟨h.1, fun x => ih x _ _ _ _ _ (h.2 x) le⟩
  | sample m next ih => exact fun q c n k r h le x => ih x _ _ _ _ _ (h x) le
  | nextBatch next ih =>
    rintro q c (_ | n) k r h le
    · trivial
    exact fun s => ⟨by omega, by omega, fun e => ih _ _ _ _ _ _ (h _) (by omega)⟩
  | ask => intros; trivial

theorem steps_bundle (V : World PMF I) (sched) (a : Adversary (outer I File)) : ∀ q c n k (v : ServiceView I) s, a.Bounded q 0 c →
    v.batches.length = k → v.asks.length = k →
    (bundle b make V).steps sched a n (seen make v) (s, k) =
      (V.steps (fun u => (sched (seen make u)).map fun _ => b) (inner make a n k) n v s).map (seen make) := by
  induction a with
  | stop => intros; simp only [World.steps, inner, pure_is, PMF.pure_map]
  | query i next ih =>
    intro q c n k v s h e e'
    simp only [World.steps, inner, bind_is, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x.1 _ _ n k { v with trace := v.trace ++ [(i, x.1)] } x.2 (h.2 _) e e')
  | sample m next ih =>
    intro q c n k v s h e e'
    simp only [World.steps, inner, bind_is, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x _ _ n k { v with randomSamples := v.randomSamples ++ [x.1] } s (h _) e e')
  | nextBatch next ih =>
    rintro q c (_ | n) k v s h e e'
    · simp only [World.steps, inner, pure_is, PMF.pure_map]
    simp only [World.steps, inner]
    cases sched (seen make v) with
    | none => simp only [Option.map_none, pure_is, PMF.pure_map]
    | some x =>
      simp only [Option.map_some, bind_is, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun x => congrArg _ (funext fun y => Eq.trans ?_
        (ih _ _ _ n (k + 1) { v with batches := v.batches ++ [x.1], asks := v.asks ++ [(k, default, y.1)] } y.2 (h _) (by simp [e]) (by simp [e']))))
      simp only [seen, Function.comp, List.zipWith_append (e.trans e'.symm), List.zipWith_cons_cons, List.zipWith_nil_left]
  | ask => intro q c n k v s h; exact absurd h.1 (lt_irrefl 0)

variable {admits : I.Mode → List ClientRequest → Prop} {k q r : ℕ} (ok : admits b.mode (b.members.map (·.1))) (le : k ≤ r)

abbrev outerLimits (k q : ℕ) : Limits Unit := ⟨fun _ requests => requests = [], k, q, 0⟩

def innerRun (run : Run (outer I File) (outerLimits k q)) : Run I ⟨admits, k, q, r⟩ where
  scheduler u := (run.scheduler (seen make u)).map fun _ => b
  adversary c p := inner make (run.adversary c p) run.batchCount 0
  batchCount := run.batchCount
  fits u x m := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; exact ok
  bounded c p := inner_bounded make _ _ _ _ _ _ (run.bounded c p) (run.few.trans le)
  few := run.few

theorem experiment_bundle (V : World PMF I) (run : Run (outer I File) (outerLimits k q)) : let run' := innerRun b make ok le run
    (bundle b make V).experiment run.scheduler run.adversary run.batchCount =
      (V.experiment run'.scheduler run'.adversary run'.batchCount).map (seen make) := by
  simp only [World.experiment, bind_is, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun x => steps_bundle b make V _ _ _ _ _ 0 { commitment := x.1, published := x.2.1 } x.2.2 (run.bounded _ _) rfl rfl)

variable {A B : Type} (sim : ServiceSimulator I A B) (told : A × B)

/-- The simulator is told nothing, as the fixed batch always tells the same. -/
def bundled : ServiceSimulator (outer I File) Unit Unit :=
  let V n := bundle b make (sim.world (fun _ => PMF.pure told) n)
  { State := (V 0).State
    start n := (V n).start
    query := (V 0).query
    batch s _ _ _ := ((V 0).batch s ⟨(), []⟩).map fun x => (x.1.2.1, fun _ => (), x.2)
    ask s _ _ _ := PMF.pure (none, s) }

theorem simulator_worlds {leak} (fixed : leak b = PMF.pure told) (n) :
    Worlds ((bundled b make sim told).world (fun _ => PMF.pure ((), ())) n) (bundle b make (sim.world leak n)) (outerLimits k q) fun _ s s' => s.1 = s' where
  start := by
    simp only [ServiceSimulator.world, bundled, PMF.map_comp]
    exact Lift.maps fun _ => ⟨rfl, rfl, rfl⟩
  draw := rfl
  query := by
    rintro _ s _ i rfl
    simp only [ServiceSimulator.world, bundled, PMF.map_comp]
    exact Lift.maps fun _ => ⟨rfl, rfl⟩
  batch := by
    rintro _ s _ ⟨_, members⟩ rfl - none
    obtain rfl := List.map_eq_nil_iff.1 none
    simp only [ServiceSimulator.world, bundled, fixed, bind_is, pure_is, PMF.pure_bind, PMF.bind_map, PMF.bind_bind]
    refine Lift.same fun x => ?_
    exact Lift.maps fun _ => ⟨rfl, rfl⟩
  bitCheck := by
    rintro _ s _ j _ rfl -
    simp only [ServiceSimulator.world, bundled]
    split
    · exact Lift.pure ⟨rfl, rfl⟩
    · rw [PMF.pure_map]; exact Lift.pure ⟨rfl, rfl⟩

include ok le in
theorem hides {Z : Service I} {Z' : Service (outer I File)} {leak ε} (fixed : leak b = PMF.pure told)
    (same : ∀ h, ∃ R, Worlds (atHash Z' h) (bundle b make (atHash Z h)) (outerLimits k q) R)
    (z : ZeroKnowledgeBy sim Z leak ⟨admits, k, q, r⟩ ε) :
    ZeroKnowledgeBy (bundled b make sim told) Z' (fun _ => PMF.pure ((), ())) (outerLimits k q) ε := by
  intro run
  have z := z (innerRun b make ok le run)
  dsimp only at z ⊢
  rw [(simulator_worlds b make sim told fixed _).experiment run, experiment_bundle b make ok le]
  simp only [PMF.toOuterMeasure_map_apply]
  refine ⟨le_trans (iSup_le fun event => ?_) z.1, z.2⟩
  refine le_of_eq_of_le ?_ (le_iSup _ (seen make ⁻¹' event))
  have e : Prob (Z'.world.experiment run.scheduler run.adversary run.batchCount) event = Prob (Z.world.experiment
      (innerRun b make ok le run).scheduler (innerRun b make ok le run).adversary (innerRun b make ok le run).batchCount) (seen make ⁻¹' event) := by
    refine MeasureTheory.lintegral_congr fun h => ?_
    rw [run_experiment, run_experiment, (same h).choose_spec.experiment run, experiment_bundle b make ok le, PMF.toOuterMeasure_map_apply]
  rw [e, PMF.toOuterMeasure_map_apply]; rfl

end Proofs.Alone
