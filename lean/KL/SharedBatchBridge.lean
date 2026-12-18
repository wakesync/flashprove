-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
KL/SharedBatchBridge.lean: a service that is zero knowledge, read as an argument of the primitive; completeness and binding for one client in a shared batch.
After Library/FaceProof/ProofServiceSteps and OneTheoremBinding, made general in instance and witness. -/
import KL.SharedBatch

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open CommitAndProve

namespace VerifiableInference.InBatch
section bridge
variable {I : Interface} {Ix X W PP ISK Pf Now Later : Type} (seen : Shown I → X × Pf) (batchOf : X → W → Batch I.Mode)

def adversaryOf : AdvVerifier 256 X Pf → Adversary I
  | .halt => .stop
  | .query input next => .query input fun answer => adversaryOf (next answer)
  | .sample bound next => .sample bound fun draw => adversaryOf (next draw)
  | .request next => .nextBatch fun shown => adversaryOf (next (seen shown).1 (seen shown).2)

def viewOf (view : ServiceView I) : CommitAndProve.View 256 Commitment X Pf := ⟨view.commitment, view.batches.map seen, view.queryLog, view.randomSamples⟩

def schedulerOf (Z : ViewEnv 256 Commitment X W Pf) (view : ServiceView I) : Option (Batch I.Mode) := (Z (viewOf seen view)).map fun xw => batchOf xw.1 xw.2

theorem bounded : ∀ (V : AdvVerifier 256 X Pf) (queries n : ℕ), V.QueryBound queries → (adversaryOf seen V).Bounded queries 0 n
  | .halt, _, _, _ => trivial
  | .query _ _, 0, _, h => h.elim
  | .query _ next, q + 1, n, h => ⟨Nat.succ_pos _, fun answer => bounded (next answer) q n (h answer)⟩
  | .sample _ next, q, n, h => fun draw => bounded (next draw) q n (h draw)
  | .request next, q, n, h => fun _ => bounded (next _ _) q (n + 1) (h _ _)

theorem viewed (view : ServiceView I) (shown : Shown I) : viewOf seen { view with batches := view.batches ++ [shown] } =
    { viewOf seen view with sessions := (viewOf seen view).sessions ++ [((seen shown).1, (seen shown).2)] } := by
  simp [viewOf]

variable {seen batchOf} {R : IndexedRelation Ix X W PP} {A : Argument 256 Ix X W Commitment ISK Pf} {i : Ix} {Z : ViewEnv 256 Commitment X W Pf} (valid : Z.IsValid R i)
include valid

theorem realSteps {service : Service I} {key : service.State → ISK} {h : Hash}
    (proves : ∀ x w, R.rel i x w → ∀ state, ((service.world.batch state (batchOf x w)).run h).map (fun made => (seen made.1, key made.2)) =
      ((A.P (key state) x w).run h).map fun π => ((x, π), key state)) :
    ∀ (V : AdvVerifier 256 X Pf) (n : ℕ) (view : ServiceView I) (state : service.State),
    ((service.world.steps (schedulerOf seen batchOf Z) (adversaryOf seen V) n view state).run h).map (viewOf seen) =
      (realLoop A Z (key state) V n (viewOf seen view)).run h
  | .halt, _, _, _ => by rw [adversaryOf, World.steps, realLoop]; exact PMF.pure_map _ _
  | .query q k, n, view, state => by rw [adversaryOf, World.steps, realLoop]; exact realSteps proves (k (h q)) n _ state
  | .sample m k, n, view, state => by
    rw [adversaryOf, World.steps, realLoop]
    show ((PMF.uniformOfFintype (Fin (m + 1))).bind fun draw => _).map _ = (PMF.uniformOfFintype (Fin (m + 1))).bind _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun draw => realSteps proves (k draw) n _ state)
  | .request _, 0, _, _ => by rw [adversaryOf, World.steps, realLoop]; exact PMF.pure_map _ _
  | .request k, n + 1, view, state => by
    rw [adversaryOf, World.steps, realLoop, schedulerOf]
    cases chosen : Z (viewOf seen view) with
    | none => exact PMF.pure_map _ _
    | some xw =>
      obtain ⟨x, w⟩ := xw
      show (((service.world.batch state (batchOf x w)).bind _).run h).map _ = ((A.P (key state) x w).bind _).run h
      let after (made : (X × Pf) × ISK) := (realLoop A Z made.2 (k made.1.1 made.1.2) n
        { viewOf seen view with sessions := (viewOf seen view).sessions ++ [(made.1.1, made.1.2)] }).run h
      rw [VerifiableInference.run_bind, CommitAndProve.run_bind, PMF.map_bind]
      calc _ = ((service.world.batch state (batchOf x w)).run h).bind (after ∘ fun made => (seen made.1, key made.2)) :=
            congrArg _ (funext fun made => (realSteps proves _ n _ made.2).trans (by rw [viewed]; rfl))
        _ = _ := by rw [← PMF.bind_map, proves x w (valid _ _ _ chosen), PMF.bind_map]; rfl

theorem idealSteps {sim : ServiceSimulator I Now Later} {leak count} {S : CommitAndProve.Simulator 256 PP Commitment X Pf} {f : sim.State → S.St}
    (answers : ∀ s q, S.answer (f s) q = (sim.query s q).map fun out => (out.1, f out.2))
    (proves : ∀ x w, R.rel i x w → ∀ state, ((sim.world leak count).batch state (batchOf x w)).map (fun made => (seen made.1, f made.2.1)) =
      (S.prove (f state.1) x).map fun out => ((x, out.1), out.2)) :
    ∀ (V : AdvVerifier 256 X Pf) (n : ℕ) (view : ServiceView I) (state : (sim.world leak count).State),
    ((sim.world leak count).steps (schedulerOf seen batchOf Z) (adversaryOf seen V) n view state).map (viewOf seen) =
      idealLoop S Z V n (viewOf seen view) (f state.1)
  | .halt, _, _, _ => by rw [adversaryOf, World.steps, idealLoop]; exact PMF.pure_map _ _
  | .query q k, n, view, state => by
    rw [adversaryOf, World.steps, idealLoop, answers, PMF.bind_map]
    show (((sim.query state.1 q).map _).bind _).map _ = _
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun out => idealSteps answers proves (k out.1) n _ (out.2, state.2))
  | .sample m k, n, view, state => by
    rw [adversaryOf, World.steps, idealLoop]
    show ((PMF.uniformOfFintype (Fin (m + 1))).bind fun draw => _).map _ = _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun draw => idealSteps answers proves (k draw) n _ state)
  | .request _, 0, _, _ => by rw [adversaryOf, World.steps, idealLoop]; exact PMF.pure_map _ _
  | .request k, n + 1, view, state => by
    rw [adversaryOf, World.steps, idealLoop, schedulerOf]
    cases chosen : Z (viewOf seen view) with
    | none => exact PMF.pure_map _ _
    | some xw =>
      obtain ⟨x, w⟩ := xw
      show (((sim.world leak count).batch state (batchOf x w)).bind _).map _ = (S.prove (f state.1) x).bind _
      let after (made : (X × Pf) × S.St) := idealLoop S Z (k made.1.1 made.1.2) n
        { viewOf seen view with sessions := (viewOf seen view).sessions ++ [(made.1.1, made.1.2)] } made.2
      rw [PMF.map_bind]
      calc _ = ((sim.world leak count).batch state (batchOf x w)).bind (after ∘ fun made => (seen made.1, f made.2.1)) :=
            congrArg _ (funext fun made => (idealSteps answers proves _ n _ made.2).trans (by rw [viewed]; rfl))
        _ = _ := by rw [← PMF.bind_map, proves x w (valid _ _ _ chosen), PMF.bind_map]; rfl

/-- **Zero knowledge of a service is privacy of an argument** whose committer, prover and simulator are the service's, read through "seen". -/
theorem privacyFor {service : Service I} {key : service.State → ISK} {sim : ServiceSimulator I Now Later} {leak admits} {S : CommitAndProve.Simulator 256 PP Commitment X Pf}
    (f : sim.State → S.St) {ζ : ℕ → ℕ → ℝ≥0∞}
    (hides : ∀ queries batches, ZeroKnowledgeBy sim service leak ⟨admits, batches, queries, 0⟩ (ζ queries batches))
    (admitted : ∀ x w, R.rel i x w → admits (batchOf x w).mode ((batchOf x w).members.map (·.1)))
    (starts : ∀ h, (service.start.run h).map (fun started => (started.1, key started.2.2)) = (A.C i).run h)
    (proves : ∀ h x w, R.rel i x w → ∀ state, ((service.world.batch state (batchOf x w)).run h).map (fun made => (seen made.1, key made.2)) =
      ((A.P (key state) x w).run h).map fun π => ((x, π), key state))
    (inits : ∀ n, S.init (R.pp i) n = (sim.start n).map fun started => (started.1, f started.2.2))
    (answers : ∀ s q, S.answer (f s) q = (sim.query s q).map fun out => (out.1, f out.2))
    (simulates : ∀ count x w, R.rel i x w → ∀ state, ((sim.world leak count).batch state (batchOf x w)).map (fun made => (seen made.1, f made.2.1)) =
      (S.prove (f state.1) x).map fun out => ((x, out.1), out.2)) :
    PrivacyFor R A S ζ i Z := by
  intro q V n few
  let run : Run I ⟨admits, n, q, 0⟩ :=
    { scheduler := schedulerOf seen batchOf Z
      adversary := fun commitment _ => adversaryOf seen (V commitment)
      batchCount := n
      fits := fun view batch chosen => by
        obtain ⟨xw, picked, rfl⟩ := Option.map_eq_some_iff.1 chosen
        exact admitted _ _ (valid _ _ _ picked)
      bounded := fun commitment _ => bounded seen _ q 0 (few commitment)
      few := le_rfl }
  obtain ⟨distant, consistent⟩ := hides q n run
  have ideal : ((sim.world leak n).experiment run.scheduler run.adversary n).map (viewOf seen) = idealExp R S V Z i n := by
    rw [idealExp, inits, PMF.bind_map]
    show (((sim.start n).map _).bind _).map _ = _
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun started => idealSteps valid answers (simulates n) (V started.1) n _ (started.2.2, []))
  have real (h) : ((service.world.experiment run.scheduler run.adversary n).mapResult (viewOf seen)).run h = (realExp A V Z i n).run h := by
    rw [RandomizedOracleAlgorithm.run_mapResult]
    show ((service.start.bind _).run h).map _ = ((A.C i).bind _).run h
    rw [VerifiableInference.run_bind, CommitAndProve.run_bind, PMF.map_bind, ← starts, PMF.bind_map]
    exact congrArg _ (funext fun started => realSteps valid (proves h) (V started.1) n _ started.2.2)
  have real' : Prob ((service.world.experiment run.scheduler run.adversary n).mapResult (viewOf seen)) = fun T => Pr (realExp A V Z i n) fun _ => T := by
    funext T
    rw [Prob_eq_Pr]
    simp only [Pr, PrCoins, RandomizedOracleAlgorithm.run_toCommitAndProve, real]
  refine ⟨?_, ?_⟩
  · have := (statisticalDistance_images_le _ _ (viewOf seen)).trans distant
    rwa [real', ideal] at this
  · rw [← ideal]
    exact (eventProbability_map _ _ _).trans consistent
end bridge

end VerifiableInference.InBatch
