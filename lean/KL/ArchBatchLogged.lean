-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchLogged.lean: in the game after the indexer, what the cheater sends may follow the whole log. So it may pick, among several clients, one whose request is wrong. Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part. -/
import KL.PathsSchemeWrap
noncomputable section
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing
open CommitAndProve.Preprocessing.Proof (bind_assoc pure_bind withTrace_map)
open Keyed.Proof.Sound (stages)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {P X α β : Type}
/-- The same queries; it also gives its log. -/
def logged : Det P → Det (P × QueryLog)
  | .done a => .done (a, [])
  | .query x k => .query x fun d => (logged (k d)).bind fun r => .done (r.1, (x, d) :: r.2)
theorem asks_logged (h) : ∀ pre : Det P, Compiler.asks h (logged pre) = Compiler.asks h pre
  | .done _ => rfl
  | .query x k => by
    have := asks_bind h (logged (k (h x))) fun r => (.done (r.1, (x, h x) :: r.2) : Det _)
    exact congrArg (_ ++ ·) (this.trans ((List.append_nil _).trans (asks_logged h (k _))))
theorem few_logged {Q} : ∀ {pre : Det P} {n}, FewAlg pre n Q → FewAlg (logged pre) n Any
  | .done _, _, _ => trivial
  | .query .., _, k => ⟨k.1, fun d => FewAlg.bind (few_logged (k.2 d)) (fun _ _ => trivial) le_rfl⟩
theorem traced_twice : ∀ c : OracleAlgorithm 256 α, c.withTrace.withTrace = c.withTrace.bind fun z => .pure (z, z.2)
  | .pure _ => rfl
  | .query q k => congrArg (OracleAlgorithm.query q) (funext fun r => by simp only [withTrace_map, traced_twice (k r), bind_assoc, pure_bind])
  | .sample n k => congrArg (OracleAlgorithm.sample n) (funext fun r => traced_twice (k r))
theorem traced_bound : ∀ (c : OracleAlgorithm 256 α) t, c.QueryBound t → c.withTrace.QueryBound t
  | .pure _, _, _ => trivial
  | .query .., 0, b => b.elim
  | .query _ k, t + 1, b => fun r => Proof.queryBound_map _ _ _ (traced_bound (k r) t (b r))
  | .sample _ k, t, b => by cases t <;> exact fun r => traced_bound (k r) _ (b r)
theorem alg_bind : ∀ (a : Det α) (f : α → Det β), Wrap.alg (a.bind f) = (Wrap.alg a).bind fun x => Wrap.alg (f x)
  | .done _, _ => rfl
  | .query q k, f => congrArg (OracleAlgorithm.query q) (funext fun r => alg_bind (k r) f)
theorem logged_eq (next : P → OracleAlgorithm 256 α) : ∀ (pre : Det P) (g : α → QueryLog → β), ((Wrap.alg (logged pre)).bind fun p => (next p.1).withTrace.bind fun c => .pure (g c.1 (p.2 ++ c.2))).withTrace =
    ((Wrap.alg pre).bind next).withTrace.bind fun z => .pure (g z.1 z.2, z.2)
  | .done a, g => by
    show ((next a).withTrace.bind fun c => .pure (g c.1 c.2)).withTrace = (next a).withTrace.bind _
    rw [withTrace_map, traced_twice, bind_assoc]; rfl
  | .query q k, g => congrArg (OracleAlgorithm.query q) (funext fun r => by
    have := logged_eq next (k r) fun a l => g a ((q, r) :: l)
    simp only [alg_bind, bind_assoc, Wrap.alg, pure_bind, List.cons_append] at this ⊢
    rw [this]; simp only [bind_assoc, pure_bind])
/-- **The game after the indexer, where what is sent reads the log.** -/
theorem After.seeing {pre : Det P} {Wrong : Hash → Commitment × Commitment → QueryLog → X → Prop} {ε} (k : AnyFiles.After (logged pre) Wrong ε) (a b : ℕ) (C St Answer : Type)
    (committer : P → OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer) (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
    (name : C × St → Commitment × Commitment) (sent : C × St → QueryLog → Answer → X) :
    ∫⁻ hash, CommitAndProve.prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) {z | Wrong (endRule.on hash) (name z.1.1) z.1.2 (sent z.1.1 z.1.2 z.2)} ∂uniformRandomOracle ≤ ε (a + b) := by
  refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun hash => ?_) (k a b C (St × QueryLog) Answer (fun p => (committer p.1).withTrace.bind fun c => .pure (c.1.1, c.1.2, p.2 ++ c.2)) (fun c => prover (c.1, c.2.1))
    (fun _ => Proof.queryBound_map _ _ _ (traced_bound _ _ (few _))) (fun _ => few' _) (fun c => name (c.1, c.2.1)) fun c => sent (c.1, c.2.1) c.2.2)
  simp only [stages, ← Indexed.Proof.alg_eq, logged_eq committer pre fun c l => (c.1, c.2, l), CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, CommitAndProve.prob_bind, CommitAndProve.prob_pure, Set.mem_ofPred_eq]
end KL.Keyed.InBatches
