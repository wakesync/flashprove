-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarKit.lean: tools on worlds: one law under another with a slack, step by step; an adversary that is a tree; counts of queries; programs in turn. -/
import KL.StarOnly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Prob HashCore HashCore.ZK Posting Extending
open RandomizedOracleAlgorithm (each)
variable {α β γ δ Ω : Type} {I : Interface}
/-- The first law lies under the second but for c, and results go on with a slack of their own. -/
def Lift (a : PMF α) (b : PMF β) (R : ℝ≥0∞ → α → β → Prop) (c : ℝ≥0∞) : Prop :=
  ∀ (F : α → ℝ≥0∞) (G : β → ℝ≥0∞), (∀ x, F x ≤ 1) → (∀ c x y, R c x y → F x ≤ G y + c) → expect a F ≤ expect b G + c
namespace Lift
variable {a : PMF α} {b : PMF β} {R : ℝ≥0∞ → α → β → Prop} {R' : ℝ≥0∞ → γ → δ → Prop} {c c' : ℝ≥0∞}
theorem bind {k : α → PMF γ} {k' : β → PMF δ} (s : Lift a b R c) (t : ∀ c x y, R c x y → Lift (k x) (k' y) R' c) : Lift (a.bind k) (b.bind k') R' c := fun F G one le => by
  rw [expect_bind, expect_bind]; exact s _ _ (fun _ => Ride.expect_le_one _ one) fun c x y r => t c x y r F G one le
theorem pure {x y} (r : R c x y) : Lift (PMF.pure x) (PMF.pure y) R c := fun F G _ le => by rw [expect_pure, expect_pure]; exact le _ _ _ r
theorem mono (s : Lift a b R c) (le : c ≤ c') : Lift a b R c' := fun F G u v => (s F G u v).trans (add_le_add_right le _)
/-- One draw for both, of which few are bad. -/
theorem miss {μ : PMF Ω} {k : Ω → PMF α} {k' : Ω → PMF β} {bad : Set Ω} (rare : eventProbability μ bad ≤ c') (t : ∀ ω ∈ μ.support, ω ∉ bad → Lift (k ω) (k' ω) R c) :
    Lift (μ.bind k) (μ.bind k') R (c + c') := fun F G one le => by
  rw [expect_bind, expect_bind, ← add_assoc, ← expect_const μ c, ← expect_add]
  refine le_trans ?_ (add_le_add_right rare _)
  rw [event_eq, ← expect_add]
  refine expect_mono_support _ fun ω m => ?_
  by_cases e : ω ∈ bad
  exacts [(Ride.expect_le_one _ one).trans (by simp [e]), (t ω m e F G one le).trans le_self_add]
theorem both {μ : PMF Ω} {k : Ω → PMF α} {k' : Ω → PMF β} (t : ∀ ω ∈ μ.support, Lift (k ω) (k' ω) R c) : Lift (μ.bind k) (μ.bind k') R c :=
  add_zero c ▸ miss (bad := ∅) (event_none fun _ _ => id) fun ω m _ => t ω m
theorem maps {μ : PMF Ω} {f : Ω → α} {g : Ω → β} (t : ∀ ω ∈ μ.support, R c (f ω) (g ω)) : Lift (μ.map f) (μ.map g) R c := both fun ω m => pure (t ω m)
/-- A near law in the place of the first. -/
theorem near {a' : PMF α} (u : ∀ F : α → ℝ≥0∞, (∀ x, F x ≤ 1) → expect a' F ≤ expect a F + c') (s : Lift a b R c) : Lift a' b R (c + c') := fun F G one le =>
  (u F one).trans ((add_le_add_left (s F G one le) _).trans_eq (add_assoc ..))
theorem event {a b : PMF α} (s : Lift a b (fun _ => Eq) c) (E) : eventProbability a E ≤ eventProbability b E + c := by
  rw [event_eq, event_eq]; exact s _ _ (fun x => by by_cases m : x ∈ E <;> simp [m]) fun _ _ _ e => e ▸ le_self_add
end Lift
/-- Two worlds go along a relation of their states, which knows the batches and queries that are left and the slack. -/
structure Along (W W' : World PMF I) (ok : VerifiableInference.Batch I.Mode → Prop) (R : ℕ → ℕ → ℝ≥0∞ → W.State → W'.State → Prop) : Prop where
  draw : ∀ b, W.draw b = W'.draw b
  query : ∀ n q c s s' x, R n (q + 1) c s s' → Lift (W.query s x) (W'.query s' x) (fun c a b => a.1 = b.1 ∧ R n q c a.2 b.2) c
  batch : ∀ n q c s s' x, ok x → R (n + 1) q c s s' → Lift (W.batch s x) (W'.batch s' x) (fun c a b => a.1 = b.1 ∧ R n q c a.2 b.2) c
  part : ∀ n q c s s' i x, R n q c s s' → Lift (W.part s i x) (W'.part s' i x) (fun c a b => a.1 = b.1 ∧ R n q c a.2 b.2) c
section
variable {W W' : World PMF I} {ok R}
theorem Along.steps (k : Along W W' ok R) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) : ∀ (A : Adversary I) n q p seen c view s s', A.Bounded q p seen → R n q c s s' →
    Lift (W.steps scheduler A n view s) (W'.steps scheduler A n view s') (fun _ => Eq) c
  | .stop, _, _, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _, _, _ => .pure rfl
  | .query _ _, _, 0, _, _, _, _, _, _, b, _ => absurd b.1 (lt_irrefl _)
  | .query x next, n, q + 1, _, _, _, _, _, _, b, r => (k.query _ _ _ _ _ x r).bind fun _ ⟨a, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact k.steps fits (next a) n q _ _ _ _ _ _ (b.2 a) r
  | .sample d next, n, q, _, _, _, _, _, _, b, r => by
    simp only [World.steps, k.draw]; exact .both fun i _ => k.steps fits (next i) n q _ _ _ _ _ _ (b i) r
  | .nextBatch next, n + 1, q, _, _, _, view, _, _, b, r => by
    simp only [World.steps]
    cases c : scheduler view with
    | none => exact .pure rfl
    | some x => exact (k.batch _ _ _ _ _ x (fits view x c) r).bind fun _ ⟨a, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact k.steps fits (next a) n q _ _ _ _ _ _ (b a) r
  | .askPart i x next, n, q, _, _, _, _, _, _, b, r => (k.part _ _ _ _ _ i x r).bind fun _ ⟨a, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact k.steps fits (next a) n q _ _ _ _ _ _ (b.2.2 a) r
variable {limits : Limits I.Mode} (run : Run I limits)
theorem Along.experiment (k : Along W W' (fun b => limits.admits b.mode (b.members.map (·.1))) R) {c}
    (start : Lift W.start W'.start (fun c a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ R run.batchCount limits.queries c a.2.2 b.2.2) c) (E) :
    eventProbability (W.experiment run.scheduler run.adversary run.batchCount) E ≤ eventProbability (W'.experiment run.scheduler run.adversary run.batchCount) E + c :=
  Lift.event (start.bind fun _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨e, e', r⟩ => by cases e; cases e'; exact k.steps run.fits _ _ _ _ _ _ _ _ _ (run.bounded ..) r) E
end
theorem prob_le {a : ROA α} {b : ROA β} {E F c} (le : ∀ h, eventProbability (a.run h) E ≤ eventProbability (b.run h) F + c) : VerifiableInference.Prob a E ≤ VerifiableInference.Prob b F + c := by
  have : MeasureTheory.IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  exact (prob_add b F le).trans_eq (by rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one])
variable {W W' : World RandomizedOracleAlgorithm I} {limits : Limits I.Mode}
/-- One world under another in every run. -/
def Below (W W' : World RandomizedOracleAlgorithm I) (limits : Limits I.Mode) (c : ℝ≥0∞) : Prop := ∀ (run : Run I limits) E,
  VerifiableInference.Prob (W.experiment run.scheduler run.adversary run.batchCount) E ≤ VerifiableInference.Prob (W'.experiment run.scheduler run.adversary run.batchCount) E + c
theorem Below.near {c} (k : Below W W' limits c) : W.Near W' limits c := fun run => distance_le (k run)
theorem Below.trans {W'' c c'} (k : Below W W' limits c) (k' : Below W' W'' limits c') : Below W W'' limits (c' + c) := fun run E => (k run E).trans ((add_le_add_left (k' run E) _).trans_eq (add_assoc ..))
theorem Below.of_along {c} (k : ∀ h, ∃ R, Along (W.at h) (W'.at h) (fun b => limits.admits b.mode (b.members.map (·.1))) R ∧ ∀ n ≤ limits.batches,
    Lift (W.start.run h) (W'.start.run h) (fun c a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ R n limits.queries c a.2.2 b.2.2) c) : Below W W' limits c := fun run E => prob_le fun h => by
  obtain ⟨R, a, b⟩ := k h
  rw [World.experiment_at, World.experiment_at]; exact a.experiment run (b _ run.few) E
/-- **A tree of moves is a run.** -/
theorem tree_near {Out : Type} {ε} (near : W.Near W' limits ε) (root : Commitment → I.Published → Posting.Tree I Out) {n} (few : n ≤ limits.batches)
    (ok : ∀ c p, (root c p).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c p).erase.Bounded limits.queries limits.parts 0) (E) :
    VerifiableInference.Prob (W.start.bind fun s => (root s.1 s.2.1).out W n s.2.2) E ≤ VerifiableInference.Prob (W'.start.bind fun s => (root s.1 s.2.1).out W' n s.2.2) E + ε := by
  have := near ⟨scheduler root, fun c p => (root c p).erase, n, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩
  have e (V : World RandomizedOracleAlgorithm I) : (V.start.bind fun s => (root s.1 s.2.1).out V n s.2.2) = _ := (experiment_back V root n).symm
  rw [e, e]
  simp only [statisticalDistance, Prob, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at this ⊢
  exact tsub_le_iff_left.1 ((le_max_left _ _).trans ((le_iSup_of_le (back root ⁻¹' E) le_rfl).trans this))
theorem steps_bound {turn scheduler} (draw : ∀ b, (W.draw b).QueryBound 0) (query : ∀ s x, (W.query s x).QueryBound 1) (batch : ∀ s x, (W.batch s x).QueryBound turn) (part : ∀ s i x, (W.part s i x).QueryBound 0) :
    ∀ (A : Adversary I) n q p seen view s, A.Bounded q p seen → (W.steps scheduler A n view s).QueryBound (q + n * turn)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => trivial
  | .query _ next, n, q, _, _, _, _, b => qb_mono _ (ManyProofsKit.qb_bind (query ..) fun a => steps_bound draw query batch part (next a.1) n _ _ _ _ _ (b.2 _)) (by have := b.1; omega)
  | .sample _ next, n, q, _, _, _, _, b => qb_mono _ (ManyProofsKit.qb_bind (draw _) fun a => steps_bound draw query batch part (next a) n _ _ _ _ _ (b _)) (by omega)
  | .askPart _ _ next, n, q, _, _, _, _, b => qb_mono _ (ManyProofsKit.qb_bind (part ..) fun a => steps_bound draw query batch part (next a.1) n _ _ _ _ _ (b.2.2 _)) (by omega)
  | .nextBatch next, n + 1, q, _, _, view, _, b => by
    simp only [World.steps]
    cases scheduler view with
    | none => trivial
    | some x => exact qb_mono _ (ManyProofsKit.qb_bind (batch ..) fun a => steps_bound draw query batch part (next a.1) n _ _ _ _ _ (b _)) (by rw [Nat.succ_mul]; omega)
theorem qb_values {v} : ∀ {a : ROA α} {q}, a.QueryBound q → (a.withValues v).QueryBound q
  | .done _, _, _ => trivial
  | .query _ _, 0, b => b.elim
  | .query x k, q + 1, b => by
    rw [RandomizedOracleAlgorithm.withValues]; split
    exacts [qb_mono _ (qb_values (b _)) q.le_succ, fun d => qb_values (b d)]
  | .sample _ k, q, b => by rw [RandomizedOracleAlgorithm.withValues]; rw [RandomizedOracleAlgorithm.QueryBound] at b ⊢; exact fun i => qb_values (b i)
/-! ## Programs in turn -/
theorem qb_each {c} : ∀ {n} {α : Fin n → Type} {f : ∀ i, ROA (α i)}, (∀ i, (f i).QueryBound c) → (each f).QueryBound (n * c)
  | 0, _, _, _ => trivial
  | n + 1, _, _, b => qb_mono _ (ManyProofsKit.qb_bind (b 0) fun _ => qb_done (qb_each fun i => b i.succ) _) (by rw [Nat.succ_mul]; omega)
variable {h h' : Hash}
theorem run_each {n} {α : Fin (n + 1) → Type} (f : ∀ i, ROA (α i)) : (each f).run h = ((f 0).run h).bind fun a => ((each fun i => f i.succ).run h).map (Fin.cons a) := by
  simp only [each, Ride.run_bind]; rfl
theorem mem_each : ∀ {n} {α : Fin n → Type} {f : ∀ i, ROA (α i)} {a}, a ∈ ((each f).run h).support → ∀ i, a i ∈ ((f i).run h).support
  | 0, _, _, _, _ => finZeroElim
  | _ + 1, _, _, _, m => by
    obtain ⟨x, u, m⟩ := mem_bind m; obtain ⟨y, v, rfl⟩ := mem_map_run m
    exact Fin.cases u (mem_each v)
/-- Programs with mapped laws, also at two hash functions. -/
theorem each_map : ∀ {n} {α β : Fin n → Type} {f : ∀ i, ROA (α i)} {g : ∀ i, ROA (β i)} (φ : ∀ i, α i → β i), (∀ i, (g i).run h' = ((f i).run h).map (φ i)) → (each g).run h' = ((each f).run h).map fun a i => φ i (a i)
  | 0, _, _, _, _, _, _ => (congrArg PMF.pure (funext finZeroElim)).trans (PMF.pure_map ..).symm
  | _ + 1, _, _, _, _, φ, e => by
    rw [run_each, run_each, e, each_map (fun i => φ i.succ) fun i => e i.succ, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun a => (PMF.map_comp ..).trans ((congrArg (PMF.map · _) (funext fun r => funext (Fin.cases rfl fun _ => rfl))).trans (PMF.map_comp ..).symm))
/-- One program first, in the place of another. -/
theorem each_first : ∀ {n} {α : Fin n → Type} {f g : ∀ i, ROA (α i)} (j), (∀ i ≠ j, g i = f i) → (each f).run h = ((f j).run h).bind fun a => ((each g).run h).map (Function.update · j a)
  | n + 1, _, f, g, j, e => by
    rw [run_each, run_each]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    induction j using Fin.cases with
    | zero => simp only [Fin.update_cons_zero, PMF.bind_const, fun i : Fin n => e i.succ (Fin.succ_ne_zero i)]
    | succ j =>
      rw [each_first (f := fun i => f i.succ) (g := fun i => g i.succ) j fun i ne => e _ fun c => ne (Fin.succ_injective _ c), e 0 (Fin.succ_ne_zero j).symm, PMF.bind_comm]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_update]
end FlashProve.Compiler.Star
