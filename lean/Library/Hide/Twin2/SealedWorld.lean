-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedWorld.lean: a world (Face/Service) whose steps are programs with salted commitments and may abort, run step by step: the run of its whole
experiment is the experiment of a world of laws that keeps the run's state (table, salts drawn). Generic: no service, no prover.
-/
import Hide.Twin2.Sealed
import Hide.Twin2.Under

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

variable {ι S α β Θ : Type} {I : Interface}

instance : Monad (G ι S) where
  pure := G.done
  bind := G.bind

theorem runG_bind (x : OptionT (G ι S) α) (f : α → OptionT (G ι S) β) :
    (x >>= f).run = x.run.bind fun o => o.elim (G.done none) fun a => (f a).run := by
  show x.run.bind _ = x.run.bind _
  congr 1; funext o; cases o <;> rfl

/-- A way to run programs from a state: it runs a program after another from the state that the first leaves, and a draw leaves the state. -/
structure Runner (J : ∀ α : Type, G ι S α → Θ → PMF (α × Θ)) : Prop where
  done : ∀ {α : Type} (a : α) (θ : Θ), J α (.done a) θ = PMF.pure (a, θ)
  bind : ∀ {α β : Type} (g : G ι S α) (f : α → G ι S β) (θ : Θ), J β (g.bind f) θ = (J α g θ).bind fun z => J β (f z.1) z.2
  sample : ∀ {α : Type} (b : ℕ) (k : Fin (b + 1) → G ι S α) (θ : Θ), J α (.sample b k) θ = (unif (Fin (b + 1))).bind fun d => J α (k d) θ

/-- The world of laws: each step is run from the state that the steps before have left. -/
def ranWorld (W : World (OptionT (G ι S)) I) (J : ∀ α : Type, G ι S α → Θ → PMF (α × Θ)) (θ₀ : Θ) : World (OptionT PMF) I where
  State := W.State × Θ
  start := OptionT.mk ((J _ W.start.run θ₀).map fun z => z.1.map fun x => (x.1, x.2.1, x.2.2, z.2))
  draw bound := OptionT.mk ((unif (Fin (bound + 1))).map some)
  query s x := OptionT.mk ((J _ (W.query s.1 x).run s.2).map fun z => z.1.map fun r => (r.1, r.2, z.2))
  batch s b := OptionT.mk ((J _ (W.batch s.1 b).run s.2).map fun z => z.1.map fun r => (r.1, r.2, z.2))
  part s n ask := OptionT.mk ((J _ (W.part s.1 n ask).run s.2).map fun z => z.1.map fun r => (r.1, r.2, z.2))

variable {J : ∀ α : Type, G ι S α → Θ → PMF (α × Θ)}

theorem Runner.hop (runs : Runner J) {γ δ ν : Type} (x : OptionT (G ι S) γ) (k : γ → OptionT (G ι S) ν) (θ : Θ) (g : γ → Θ → δ) (K : δ → PMF (Option ν))
    (e : ∀ c θ', (J _ (k c).run θ').map (·.1) = K (g c θ')) :
    (J _ (x >>= k).run θ).map (·.1) = obind ((J _ x.run θ).map fun z => z.1.map fun c => g c z.2) K := by
  rw [runG_bind, runs.bind, PMF.map_bind]
  unfold obind
  rw [PMF.bind_map]
  refine congrArg _ (funext fun z => ?_)
  obtain ⟨o, θ'⟩ := z
  cases o with
  | none => simp [runs.done, PMF.pure_map]
  | some c => exact e c θ'

theorem ran_steps (runs : Runner J) (W : World (OptionT (G ι S)) I) (draws : ∀ bound, (W.draw bound).run = .sample bound fun d => .done (some d)) (θ₀ : Θ)
    (scheduler : ServiceView I → Option (Batch I.Mode)) : ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (s : W.State) (θ : Θ),
      (J _ (W.steps scheduler adversary remaining view s).run θ).map (·.1) = ((ranWorld W J θ₀).steps scheduler adversary remaining view (s, θ)).run := by
  intro adversary
  induction adversary with
  | stop => intro _ view s θ; simp only [World.steps]; exact (congrArg (PMF.map _) (runs.done _ _)).trans (PMF.pure_map _ _)
  | query x next ih =>
    intro n view s θ
    simp only [World.steps, Twin.run_bind]
    refine runs.hop _ _ _ (fun (r : Digest × W.State) θ' => (r.1, r.2, θ')) _ ?_
    rintro ⟨a, s'⟩ θ'
    exact ih _ _ _ _ _
  | sample bound next ih =>
    intro n view s θ
    simp only [World.steps, Twin.run_bind]
    rw [runG_bind, draws, G.bind, runs.sample, PMF.map_bind]
    show _ = obind ((unif (Fin (bound + 1))).map some) _
    unfold obind
    rw [PMF.bind_map]
    exact congrArg _ (funext fun d => ih _ _ _ _ _)
  | nextBatch next ih =>
    intro n view s θ
    cases n with
    | zero => simp only [World.steps]; exact (congrArg (PMF.map _) (runs.done _ _)).trans (PMF.pure_map _ _)
    | succ n =>
      simp only [World.steps]
      cases scheduler view with
      | none => exact (congrArg (PMF.map _) (runs.done _ _)).trans (PMF.pure_map _ _)
      | some b =>
        simp only [Twin.run_bind]
        refine runs.hop _ _ _ (fun (r : Shown I × W.State) θ' => (r.1, r.2, θ')) _ ?_
        rintro ⟨a, s'⟩ θ'
        exact ih _ _ _ _ _
  | askPart b ask next ih =>
    intro n view s θ
    simp only [World.steps, Twin.run_bind]
    refine runs.hop _ _ _ (fun (r : Option I.Part × W.State) θ' => (r.1, r.2, θ')) _ ?_
    rintro ⟨a, s'⟩ θ'
    exact ih _ _ _ _ _

/-- **The run of the experiment is the experiment of the world of laws.** -/
theorem ran_experiment (runs : Runner J) (W : World (OptionT (G ι S)) I) (draws : ∀ bound, (W.draw bound).run = .sample bound fun d => .done (some d)) (θ₀ : Θ)
    (scheduler : ServiceView I → Option (Batch I.Mode)) (adversary : Commitment → I.Published → Adversary I) (count : ℕ) :
    (J _ (W.experiment scheduler adversary count).run θ₀).map (·.1) = ((ranWorld W J θ₀).experiment scheduler adversary count).run := by
  simp only [World.experiment, Twin.run_bind]
  refine runs.hop _ _ _ (fun (x : Commitment × I.Published × W.State) θ' => (x.1, x.2.1, x.2.2, θ')) _ ?_
  rintro ⟨c, p, s⟩ θ'
  exact ran_steps runs W draws θ₀ scheduler _ _ _ _ _

/-! ## The two runs of Hide/Twin2/Sealed -/

section runs
variable [Fintype S] [Nonempty S]

theorem lrealK_bind (f : α → G ι S β) : ∀ (g : G ι S α) (K : Env ι S) (T : Ans),
    lrealK (g.bind f) K T = (lrealK g K T).bind fun z => lrealK (f z.1) z.2.1 z.2.2
  | .done _, _, _ => by simp [G.bind, lrealK]
  | .ask _ _, _, _ | .sample _ _, _, _ | .com _ _ _, _, _ | .opn _ _ _ _, _, _ => by
    simp only [G.bind, lrealK, lrealK_bind f, PMF.bind_bind]
  | .set _ _ _, _, _ => by simp only [G.bind, lrealK, lrealK_bind f]

theorem idealF_bind (f : α → G ι S β) : ∀ (g : G ι S α) (T : Ans), idealF (g.bind f) T = (idealF g T).bind fun z => idealF (f z.1) z.2
  | .done _, _ => by simp [G.bind, idealF]
  | .ask _ _, _ | .sample _ _, _ | .com _ _ _, _ | .opn _ _ _ _, _ => by
    simp only [G.bind, idealF, idealF_bind f, PMF.bind_bind]
  | .set _ _ _, _ => by simp only [G.bind, idealF, idealF_bind f]

/-- Real hashing, from the salts drawn and the table. -/
def realRun (α : Type) (g : G ι S α) (θ : Env ι S × Ans) : PMF (α × Env ι S × Ans) := lrealK g θ.1 θ.2

/-- Labels, from the table. -/
def labelRun (α : Type) (g : G ι S α) (T : Ans) : PMF (α × Ans) := idealF g T

theorem runner_real : Runner (realRun (ι := ι) (S := S)) := ⟨fun _ _ => rfl, fun g f θ => lrealK_bind f g θ.1 θ.2, fun _ _ _ => rfl⟩

theorem runner_label : Runner (labelRun (ι := ι) (S := S)) := ⟨fun _ _ => rfl, fun g f T => idealF_bind f g T, fun _ _ _ => rfl⟩

/-- The mass of an event in a law that may abort. -/
def massOn (p : PMF (Option α)) (event : Set α) : ℝ≥0∞ := ∑' a, event.indicator (fun a => p (some a)) a

theorem massOn_eq (p : PMF (Option α)) (event : Set α) : massOn p event = expect p fun o => o.elim 0 (event.indicator 1) := by
  unfold massOn expect
  refine (tsum_congr fun a => ?_).trans ((Option.some_injective α).tsum_eq fun o ho => ?_)
  · by_cases h : a ∈ event <;> simp [h]
  · cases o with
    | none => exact absurd (by simp) ho
    | some a => exact ⟨a, rfl⟩

variable [Fintype ι]

/-- **The hop for worlds.** If the experiment is well formed, each event has under labels at most its mass under real hashing, but for the library's error. -/
theorem label_le_real {key : BitString → Option S} (W : World (OptionT (G ι S)) I) (draws : ∀ bound, (W.draw bound).run = .sample bound fun d => .done (some d))
    (scheduler : ServiceView I → Option (Batch I.Mode)) (adversary : Commitment → I.Published → Adversary I) (count : ℕ) {q n : ℕ} {T : Ans}
    {Q : Option (ServiceView I) → Coms ι S → Set ι → ℕ → Prop} (wf : WFP key (W.experiment scheduler adversary count).run (fun _ => none) ∅ q Q)
    (small : Small key T n) (event : Set (ServiceView I)) :
    massOn ((ranWorld W labelRun T).experiment scheduler adversary count).run event ≤
      massOn ((ranWorld W realRun (fun _ => none, T)).experiment scheduler adversary count).run event +
        (n + q + Fintype.card ι) * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
  rw [massOn_eq, massOn_eq, ← ran_experiment runner_label W draws, ← ran_experiment runner_real W draws, expect_map, expect_map]
  refine idealF_le_lrealK wf.wfs wf.once small (fun o => o.elim 0 (event.indicator 1)) fun o => ?_
  cases o with
  | none => simp
  | some a => by_cases h : a ∈ event <;> simp [h]

end runs

end FlashProve.Compiler.Twin2
