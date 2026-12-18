-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Lazy.lean: the real world as a world of laws. World.lazy runs each step of a world of experiments against a table of the answers so far
(Table.answer) and keeps the table in its state. Its experiment's law is the law of the world's experiment, the hash function sampled
as it is asked: uniform (Prob), or with the table's values at the start (ProbWithValues).
No bound on programs.
-/
import Hide.Twin2.Base

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open Prob VerifiableInference HashCore.ZK

variable {I : Interface} {α β : Type}

/-! ## Programs against a table -/

/-- The result and the table after. -/
abbrev tabled (a : ROA α) (T : VerifiableInference.Table) : PMF (α × VerifiableInference.Table) := a.answeredBy VerifiableInference.Table.answer T

theorem tabled_bind (k : α → ROA β) : ∀ (a : ROA α) (T : VerifiableInference.Table), tabled (a.bind k) T = (tabled a T).bind fun z => tabled (k z.1) z.2
  | .done a, T => (PMF.pure_bind (a, T) fun z => tabled (k z.1) z.2).symm
  | .query x next, T => by
    show (VerifiableInference.Table.answer T x).bind (fun z => tabled ((next z.1).bind k) z.2) = ((VerifiableInference.Table.answer T x).bind _).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun z => tabled_bind k (next z.1) z.2)
  | .sample b next, T => by
    show (PMF.uniformOfFintype _).bind (fun i => tabled ((next i).bind k) T) = ((PMF.uniformOfFintype _).bind _).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun i => tabled_bind k (next i) T)

theorem tabled_done (a : α) (T : VerifiableInference.Table) : tabled (.done a : ROA α) T = PMF.pure (a, T) := rfl

/-- The lazy run is the run against a table, without the table. -/
theorem lrun_tabled (a : ROA α) (T : VerifiableInference.Table) : lrun a T = (tabled a T).map Prod.fst := by
  have e : a = a.bind .done := by
    induction a with
    | done _ => rfl
    | query x next ih => exact congrArg (RandomizedOracleAlgorithm.query x) (funext ih)
    | sample b next ih => exact congrArg (RandomizedOracleAlgorithm.sample b) (funext ih)
  conv_lhs => rw [e, AtStart.lrun_made]
  rfl

/-! ## The world -/

/-- **A world of experiments as a world of laws**, from a table on. -/
def _root_.VerifiableInference.World.lazy (W : VerifiableInference.World RandomizedOracleAlgorithm I) (T₀ : VerifiableInference.Table) : VerifiableInference.World PMF I where
  State := W.State × VerifiableInference.Table
  start := (tabled W.start T₀).map fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2)
  draw bound := (tabled (W.draw bound) fun _ => none).map Prod.fst
  query s x := (tabled (W.query s.1 x) s.2).map fun z => (z.1.1, z.1.2, z.2)
  batch s b := (tabled (W.batch s.1 b) s.2).map fun z => (z.1.1, z.1.2, z.2)
  part s n ask := (tabled (W.part s.1 n ask) s.2).map fun z => (z.1.1, z.1.2, z.2)

/-- The draws of the world make no query. -/
def Draws (W : VerifiableInference.World RandomizedOracleAlgorithm I) : Prop := ∀ bound, W.draw bound = .sample bound .done

theorem draws_world (service : Service I) : Draws service.world := fun _ => rfl

theorem tabled_draw {W : VerifiableInference.World RandomizedOracleAlgorithm I} (h : Draws W) (bound : ℕ) (T : VerifiableInference.Table) (k : Fin (bound + 1) → ROA β) :
    tabled ((W.draw bound).bind k) T = (PMF.uniformOfFintype (Fin (bound + 1))).bind fun i => tabled (k i) T := by
  rw [h bound]; rfl

theorem lazy_draw {W : VerifiableInference.World RandomizedOracleAlgorithm I} (h : Draws W) (T₀ : VerifiableInference.Table) (bound : ℕ) :
    (W.lazy T₀).draw bound = PMF.uniformOfFintype (Fin (bound + 1)) := by
  show (tabled (W.draw bound) fun _ => none).map Prod.fst = _
  rw [h bound]
  show ((PMF.uniformOfFintype (Fin (bound + 1))).bind fun i => PMF.pure (i, _)).map Prod.fst = _
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure _

theorem lazy_steps {W : VerifiableInference.World RandomizedOracleAlgorithm I} (h : Draws W) (T₀ : VerifiableInference.Table) (scheduler : ServiceView I → Option (Batch I.Mode)) :
    ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (s : W.State) (T : VerifiableInference.Table),
      (tabled (W.steps scheduler adversary remaining view s) T).map Prod.fst = (W.lazy T₀).steps scheduler adversary remaining view (s, T) := by
  have hop : ∀ {γ δ : Type} (a : ROA γ) (k : γ → ROA (ServiceView I)) (T : VerifiableInference.Table) (g : γ × VerifiableInference.Table → δ) (K : δ → PMF (ServiceView I)),
      (∀ z, (tabled (k z.1) z.2).map Prod.fst = K (g z)) → (tabled (a.bind k) T).map Prod.fst = ((tabled a T).map g).bind K := by
    intro γ δ a k T g K e
    rw [tabled_bind, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext e)
  intro adversary
  induction adversary with
  | stop => intro _ view s T; exact PMF.pure_map _ _
  | query x next ih => intro n view s T; exact hop _ _ _ _ _ fun z => ih _ _ _ _ _
  | sample bound next ih =>
    intro n view s T
    show (tabled ((W.draw bound).bind _) T).map Prod.fst = ((W.lazy T₀).draw bound).bind _
    rw [tabled_draw h, lazy_draw h, PMF.map_bind]
    exact congrArg _ (funext fun i => ih _ _ _ _ _)
  | nextBatch next ih =>
    intro n view s T
    cases n with
    | zero => exact PMF.pure_map _ _
    | succ n =>
      simp only [VerifiableInference.World.steps]
      cases scheduler view with
      | none => exact PMF.pure_map _ _
      | some b => exact hop _ _ _ _ _ fun z => ih _ _ _ _ _
  | askPart b ask next ih => intro n view s T; exact hop _ _ _ _ _ fun z => ih _ _ _ _ _

/-- **The law of an experiment, sampled as it is asked**, is that of the world of laws. -/
theorem lazy_experiment {W : VerifiableInference.World RandomizedOracleAlgorithm I} (h : Draws W) (T₀ : VerifiableInference.Table) (scheduler : ServiceView I → Option (Batch I.Mode))
    (adversary : Commitment → I.Published → Adversary I) (n : ℕ) :
    lrun (W.experiment scheduler adversary n) T₀ = (W.lazy T₀).experiment scheduler adversary n := by
  rw [lrun_tabled]
  show (tabled (W.start.bind _) T₀).map Prod.fst = ((tabled W.start T₀).map _).bind _
  rw [tabled_bind, PMF.map_bind, PMF.bind_map]
  exact congrArg _ (funext fun z => lazy_steps h T₀ scheduler _ _ _ _ _)

variable (service : Service I) (scheduler : ServiceView I → Option (Batch I.Mode)) (adversary : Commitment → I.Published → Adversary I) (n : ℕ)

/-- The real world at prescribed values. -/
theorem real_values (T₀ : VerifiableInference.Table) : ProbWithValues T₀ (service.world.experiment scheduler adversary n) =
    eventProbability ((service.world.lazy T₀).experiment scheduler adversary n) := by
  rw [AtStart.values_lrun, lazy_experiment (draws_world service)]
  rfl

end HashCore.Hide.Twin2
