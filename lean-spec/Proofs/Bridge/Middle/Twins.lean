-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Statements.Surface.Twins
import Proofs.Bridge.Middle.Batches
import Proofs.Family.PublishedGamesBridge
/-! Same-weights proofs on the earlier record of proof strings. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
structure ExplicitSameWeights.Proof₁ (T : ExplicitSameWeights) where
  layout : T.iop.BatchLayout
  request : ProofRequest
  strings : ProofStrings
  opening : Bytes
def ExplicitSameWeights.accepts₁ (T : ExplicitSameWeights)
    (C C₀ : Commitment) (π : T.Proof₁) : DeterministicAlgorithm Bool :=
  decides (T.iop.checkAll₁ C C₀ π.request ⟨π.layout, {}, π.strings⟩ π.opening)

def ExplicitSameWeights.IsKnowledgeSound₁ (T : ExplicitSameWeights)
    (E E₀ : Commitment → Trace → Option KL.Eval.LanguageModel)
    (ε : (tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
      (Commitment × Commitment) tC (BoundedAdaptive tP k T.Proof₁ Bool)),
    Pr (do
        let (((C, C₀), state), tr) ← (adversary.firstStage ()).val.withTrace
        let responses ←
          (adversary.secondStage state).val.submissions (T.accepts₁ C C₀)
        pure (∃ π, (π, true) ∈ responses ∧ ¬ ∃ M ∈ E₀ C₀ tr, M ∈ E C tr))
      ≤ ε tC tP k


variable {T : ExplicitSameWeights}
@[reducible] def ExplicitSameWeights.Proof.old (π : T.Proof) (C₀ : Commitment) : T.Proof₁ := ⟨π.layout, π.request, π.shared.old C₀ π.part.1, π.part.2⟩
@[reducible] def ExplicitSameWeights.Proof₁.new (π : T.Proof₁) : T.Proof := ⟨π.layout, π.request, π.strings.new, π.strings.slotString, π.opening⟩
theorem decides_guard {p : Prop} [Decidable p] {c : Check Unit} : decides (do guard p; c) = if p then decides c else pure false := by
  by_cases h : p <;> simp only [guard, h, if_true, if_false, pure_bind] <;> rfl
theorem accepts_old (C C₀) (π : T.Proof) : T.accepts₁ C C₀ (π.old C₀) = T.accepts C C₀ π := congrArg decides (checkAll_old C C₀ π.request ⟨π.layout, {}, π.shared⟩ ..)
theorem accepts_new (C C₀) (π : T.Proof₁) : T.accepts₁ C C₀ π = if π.strings.safeguardCommitment = C₀ then T.accepts C C₀ π.new else pure false :=
  (congrArg decides (checkAll_new C C₀ π.request ⟨π.layout, {}, π.strings⟩ _)).trans decides_guard
/-- Submissions that name a commitment, which a guard compares, and submissions without it. -/
theorem guarded_iff {Cs M M₁ : Type} (up : Cs → M → M₁) (down : M₁ → M) (ok : Cs → M₁ → Prop) {v : Cs → M → DeterministicAlgorithm Bool} {v₁ : Cs → M₁ → DeterministicAlgorithm Bool}
    {Bad : Cs → Trace → M → Prop} {Bad₁ : Cs → Trace → M₁ → Prop} {ε : ℕ → ℕ → ℕ → ℝ≥0∞} (hu : ∀ C x, v₁ C (up C x) = v C x) (hd : ∀ C x, v₁ C x = if ok C x then v C (down x) else pure false)
    (bu : ∀ C tr x, Bad C tr x → Bad₁ C tr (up C x)) (bd : ∀ C tr x, Bad₁ C tr x → Bad C tr (down x)) :
    (∀ tC tP k (A : StatefulAdversary Unit Cs tC (BoundedAdaptive tP k M₁ Bool)), Prob (do
        let y ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage y.1.2).val.submissions (v₁ y.1.1)
        pure (∃ x, (x, true) ∈ l ∧ Bad₁ y.1.1 y.2 x)) {won | won} ≤ ε tC tP k) ↔
    ∀ tC tP k (A : StatefulAdversary Unit Cs tC (BoundedAdaptive tP k M Bool)), Prob (do
        let y ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage y.1.2).val.submissions (v y.1.1)
        pure (∃ x, (x, true) ∈ l ∧ Bad y.1.1 y.2 x)) {won | won} ≤ ε tC tP k := by
  have mono {α} (a : RandomizedAlgorithm α) {f g : α → Prop} (k : ∀ h, ∀ x ∈ (a.run h).support, f x → g x) : Prob (a >>= fun x => pure (f x)) {won | won} ≤ Prob (a >>= fun x => pure (g x)) {won | won} :=
    MeasureTheory.lintegral_mono fun h => by
      have e (f : α → Prop) : ((a >>= fun x => pure (f x)).run h).toOuterMeasure {won | won} = (a.run h).toOuterMeasure {x | f x} := by
        rw [bind_pure_comp, RandomizedAlgorithm.run_map, PMF.toOuterMeasure_map_apply]; rfl
      simp only [e]; exact PMF.toOuterMeasure_mono _ fun x m => k h x m.2 m.1
  have said (h) {N} (f : N → DeterministicAlgorithm Bool) (B : AdaptiveAdversary N Bool Unit) : ∀ l ∈ ((B.submissions f).run h).support, ∀ x ∈ l, x.2 = (f x.1).evaluate h := by
    induction B with
    | done => rintro _ m; cases (PMF.mem_support_pure_iff ..).1 m; nofun
    | query _ _ ih => exact ih _
    | sample _ _ ih =>
      intro l m; simp only [AdaptiveAdversary.submissions, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨x, _, m⟩ := m; exact ih x l m
    | send m _ ih =>
      simp only [AdaptiveAdversary.submissions, lift_eq, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      rintro _ ⟨l, u, rfl⟩; exact List.forall_mem_cons.2 ⟨rfl, ih _ l u⟩
  refine forall₃_congr fun tC tP k => ⟨fun h A => ?_, fun h A => ?_⟩
  · refine le_trans ?_ (h ⟨Cs × A.State, fun _ => Proofs.Games2.mapB (fun y => (y.1, y)) (A.firstStage ()), fun s => ⟨(A.secondStage s.2).1.recast (up s.1) id, AdaptiveAdversary.recast_bound (A.secondStage s.2).2⟩⟩)
    simp only [Proofs.Games2.mapB, Proofs.Games2.log_map, bind_map_left, AdaptiveAdversary.recast_submissions, Prod.map_fst, Prod.map_snd, id, Function.comp_def, hu]
    have := mono (do let y ← (A.firstStage ()).val.withTrace; let l ← (A.secondStage y.1.2).val.submissions (v y.1.1); pure (y, l))
      (f := fun z => ∃ x, (x, true) ∈ z.2 ∧ Bad z.1.1.1 z.1.2 x) (g := fun z => ∃ x, (x, true) ∈ z.2.map (Prod.map (up z.1.1.1) id) ∧ Bad₁ z.1.1.1 z.1.2 x)
      fun _ _ _ ⟨x, a, b⟩ => ⟨_, List.mem_map_of_mem (f := Prod.map _ id) a, bu _ _ _ b⟩
    simpa only [bind_assoc, pure_bind] using this
  · refine le_trans ?_ (h ⟨Cs × A.State, fun _ => Proofs.Games2.mapB (fun y => (y.1, y)) (A.firstStage ()), fun s => ⟨(A.secondStage s.2).1.guarded (ok s.1) down, AdaptiveAdversary.guarded_bound (A.secondStage s.2).2⟩⟩)
    simp only [Proofs.Games2.mapB, Proofs.Games2.log_map, bind_map_left, AdaptiveAdversary.guarded_submissions (hd _), Prod.map_fst, Prod.map_snd, id]
    have := mono (do let y ← (A.firstStage ()).val.withTrace; let l ← (A.secondStage y.1.2).val.submissions (v₁ y.1.1); pure (y, l))
      (f := fun z => ∃ x, (x, true) ∈ z.2 ∧ Bad₁ z.1.1.1 z.1.2 x) (g := fun z => ∃ x, (x, true) ∈ (z.2.filter fun y => ok z.1.1.1 y.1).map (Prod.map down id) ∧ Bad z.1.1.1 z.1.2 x)
      fun h z m ⟨x, a, b⟩ => ⟨_, List.mem_map_of_mem (f := Prod.map _ id) (List.mem_filter.2 ⟨a, by
        simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
        obtain ⟨y, -, l, u, rfl⟩ := m
        have := said h _ _ l u _ a
        rw [hd] at this; by_contra no; rw [if_neg (by simpa using no)] at this; cases this⟩), bd _ _ _ b⟩
    simpa only [bind_assoc, pure_bind] using this
attribute [local irreducible] Prob decides in
theorem twinSound_new {E X ε} : T.IsKnowledgeSound₁ E X ε ↔ T.IsKnowledgeSound E X ε :=
  guarded_iff (Cs := Commitment × Commitment) (fun C π => π.old C.2) ExplicitSameWeights.Proof₁.new (fun C π => π.strings.safeguardCommitment = C.2) (v := fun C => T.accepts C.1 C.2) (v₁ := fun C => T.accepts₁ C.1 C.2)
    (Bad := fun C tr _ => ¬ ∃ M ∈ X C.2 tr, M ∈ E C.1 tr) (Bad₁ := fun C tr _ => ¬ ∃ M ∈ X C.2 tr, M ∈ E C.1 tr) (fun _ _ => accepts_old ..) (fun _ _ => (accepts_new ..).trans (by congr)) (fun _ _ _ => id) fun _ _ _ => id
end Statements.Surface
