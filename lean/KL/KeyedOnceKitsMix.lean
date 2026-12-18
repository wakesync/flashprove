-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsMix.lean: services of kits behind a first step, and their simulator that opens the first slots alone. After KL/OnceMix and KL/KeyedKitsSlot. -/
import KL.KeyedOnceKitsBeside
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function
variable {I : Interface} {A B Report : Type} {cut : I.Part → I.Part} {less : B → B} {most : ℕ}
/-- Trim.world, from a table of answers. -/
def Trim.worldFrom [Inhabited I.Package] {P : Program I A B} {part} (g : Trim P part cut less most) (fresh : Ends P.start fun y => g.Ahead [] y.2.2 y.2.2 ∧ g.shut y.2.2 = 0) (T leak count all) (room : count * most ≤ all) :
    Shut (cutWorld cut (((P.simulatorFrom T).extend (same I).remembering).world leak count)) (((({ P with part } : Program I A B).simulatorFrom T).extend (same I).remembering).world (trimmedLeak less leak) count) (lawOf (drawBytes 32)) Hit count all :=
  let w := g.world (fresh _) leak count all room
  { Ahead := w.Ahead, few := w.few, draw := rfl, query := w.query, batch := w.batch, part := w.part
    start := by
      simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map, comp_def]
      refine (supported _).bind ?_
      rintro y _ ⟨rfl, m⟩
      exact .pure ⟨rfl, rfl, rfl, rfl, rfl, (fresh T y m).1, by simpa [(fresh T y m).2] using room⟩ }
/-- **Kits hide**, behind a first step. -/
theorem hidesKitsBehind {J : Interface} {X : Type} {Tail : X → Type} [∀ x, Fintype (Tail x)] [∀ x, Nonempty (Tail x)] {first : RandomizedOracleAlgorithm X} (S : ∀ x, Kits.Sites Report (Tail x)) (k : ℕ) (small : ∀ x e m, (((S x).life e).Q m).slots ≤ most)
    {all some : X → VerifiableInference.Table → ServiceSimulator J (Option (List Bool × List ℕ)) (Option (List Report))} {trim : J.Part → J.Part}
    (same : ∀ x, (⟨J, all x, some x, trim⟩ : Σ J : Interface, (_ → ServiceSimulator J _ _) × (_ → ServiceSimulator J _ _) × (J.Part → J.Part)) = ⟨nodes (S x).node, (S x).simulatorFrom, (S x).firstSlotsFrom k, firstSlots k⟩)
    {s leak limits ε} (zk : ZeroKnowledgeBy (.behind first all) s leak limits ε) :
    ZeroKnowledgeBy (.behind first some) (s.trimming trim) (trimmedLeak (Option.map (·.take k)) leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have one {x} (S : Kits.Sites Report (Tail x)) (small : ∀ e m, ((S.life e).Q m).slots ≤ most) L leak (limits : Limits _) : Nonempty (∀ n ≤ limits.batches, Shut (cutWorld (firstSlots k) ((S.simulatorFrom L).world leak n))
      ((S.firstSlotsFrom k L).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n (limits.batches * most)) ∧ (S.firstSlotsFrom k L).AnswersConsistently (trimmedLeak (Option.map (·.take k)) leak) limits := by
    let g := Trim.before S.turns (Trim.all (I := Ride.Linked Unit Report) (fun e => life (S.life e) k (S.life e).any (small e)) S.toKits.program.start)
    refine ⟨⟨fun n le => g.worldFrom ?_ L leak n _ (Nat.mul_le_mul_right _ le)⟩, remembering_consistent _ _ _ _⟩
    refine Ends.bind (P := fun s => ∀ e, (s.2.2.1 e).2.2.2.2 = []) ((Ends.any _).bind fun μ _ => (Ends.each (Q := fun e y => y.2.2.2.2.2.2 = []) fun e => (Ends.any _).bind fun _ _ => .done rfl).bind fun _ u => .done u) fun s u => ?_
    refine (Ends.any _).bind fun y _ => .done ⟨⟨rfl, rfl, fun e => ⟨rfl, fun _ _ => rfl, ?_⟩⟩, ?_⟩
    · exact congrArg (_, _, ·) (by rw [u e]; rfl)
    · show ∑ e, Node.shut (s.2.2.1 e).2.2 = 0
      exact Finset.sum_eq_zero fun e _ => congrArg (List.countP _) (u e)
  have each x L : Nonempty (∀ n ≤ limits.batches, Shut (cutWorld trim ((all x L).world leak n)) ((some x L).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n (limits.batches * most)) ∧
      (some x L).AnswersConsistently (trimmedLeak (Option.map (·.take k)) leak) limits := by
    have e := same x; clear same zk
    generalize all x = a, some x = b at e ⊢
    cases e; exact one _ (small x) ..
  exact Mix.trimmed hit_rare _ (Mix.ideal_behind _) (Mix.ideal_behind _) zk (fun x L => (each x L).1.some) fun x L => (each x L).2
end FlashProve.Compiler.OwnSlot
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference
variable {K : Kits} {X Drawn : Type} (first : DeterministicOracleAlgorithm X) (provider : X → K.Provider) (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn)
  (outset : ∀ x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((provider x).service model safeguards kit).within (budget kit)).State))
/-- The first step, then the draw. -/
def drawBehind : RandomizedOracleAlgorithm (X × Drawn) := first.asExperimentStep.bind fun x => draw.bind fun drawn => .done (x, drawn)
def outsetBehind (model safeguards kit) (y : X × Drawn) : RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((Provider.behind first provider).service model safeguards kit).within (budget kit)).State) :=
  (outset y.1 model safeguards kit y.2).bind fun a => .done (a.1, a.2.1, a.2.2.1, ⟨y.1, a.2.2.2⟩)
variable {first provider budget draw outset}
theorem start_behind (model safeguards h) : (((Provider.behind first provider).whole budget (drawBehind first draw) (outsetBehind first provider budget outset) model safeguards).start.run h) =
    (first.asExperimentStep.run h).bind fun x => (((provider x).whole budget draw (outset x) model safeguards).start.run h).map fun y => (y.1, y.2.1, fun kit => ((y.2.2.1 kit).1, ⟨x, (y.2.2.1 kit).2⟩), y.2.2.2) := by
  simp only [Provider.whole, Compiler.Kits.together, drawBehind, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun x => congrArg _ (funext fun ν => ?_))
  have k := Star.each_map (h := h) (h' := h) (f := (outset x model safeguards · ν)) (g := (outsetBehind first provider budget outset model safeguards · (x, ν))) (fun _ a => (a.1, a.2.1, a.2.2.1, ⟨x, a.2.2.2⟩)) fun _ => Ride.run_map ..
  exact (congrArg (PMF.bind · _) k).trans (PMF.bind_map ..)
theorem starts_behind (each : ∀ x, Starts (provider x) budget draw (outset x)) : Starts (Provider.behind first provider) budget (drawBehind first draw) (outsetBehind first provider budget outset) := fun w s h => by
  have k := congrArg (PMF.map fun y => (y.1, y.2.1, (fun kit => ((y.2.2.1 kit).1, ⟨first.evaluate h, (y.2.2.1 kit).2⟩) : ∀ kit, (((Provider.behind first provider).service w s kit).within (budget kit)).State), y.2.2.2)) (each (first.evaluate h) w s h)
  rw [start_behind]
  simp only [Provider.behind, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_comp] at k ⊢
  simp only [PMF.map_bind, PMF.pure_map]; exact (PMF.map_comp ..).trans k
/-- Each run is the first step and then a run at its value. -/
theorem real_behind (model safeguards) : Mix.Real first.asExperimentStep ((Provider.behind first provider).whole budget (drawBehind first draw) (outsetBehind first provider budget outset) model safeguards)
    fun x => (provider x).whole budget draw (outset x) model safeguards := by
  have up {x} (σ : ∀ kit, (((provider x).service model safeguards kit).within (budget kit)).State) (i a) : Function.update (β := fun kit => (((Provider.behind first provider).service model safeguards kit).within (budget kit)).State)
      (fun kit => ((σ kit).1, ⟨x, (σ kit).2⟩)) i (a.1, ⟨x, a.2⟩) = fun kit => ((Function.update σ i a kit).1, ⟨x, (Function.update σ i a kit).2⟩) := funext fun j => by
    by_cases e : j = i
    · subst e; simp only [Function.update_self]
    · simp only [Function.update_of_ne e]
  refine Mix.real_of (fun x σ => (fun kit => ((σ.1 kit).1, ⟨x, (σ.1 kit).2⟩), σ.2)) (start_behind model safeguards) (fun h x σ m l => ?_) fun h x σ i a => ?_
  · obtain ⟨kit, m⟩ := m
    simp only [Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Provider.behind, LinkingService.behind, Ride.run_bind]
    split; swap
    · simp only [pure, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map]; exact congrArg (fun z => PMF.pure (_, _, z, _)) (up σ.1 kit (_, _))
    cases m <;> simp only [bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> exact congrArg _ (funext fun _ => congrArg (fun z => PMF.pure (_, _, z, _)) (up σ.1 kit (_, _)))
  · simp only [Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Provider.behind, LinkingService.behind]
    obtain _ | kit := σ.2[i]?; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, Ride.run_bind]
    cases batchAt (σ.1 kit).1 _ <;> simp only [Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    · exact congrArg (fun z => PMF.pure (_, z, _)) (up σ.1 kit (_, _))
    · exact congrArg _ (funext fun y => congrArg (fun z => PMF.pure (_, z, _)) (up σ.1 kit ((σ.1 kit).1, y.2)))
end KL.Keyed.Kits
