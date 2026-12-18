-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/SimulatorMap.lean: answeredBy at done, pure, query, sample and bind; a congruence of bind on the support.
-/
import Face.Simulator

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
open RandomizedOracleAlgorithm

variable {I J : Interface} {Now Later : Type}

section
variable {σ α β : Type} (answer : σ → BitString → PMF (Digest × σ))

@[simp] theorem answeredBy_done (a : α) (s : σ) : (done a).answeredBy answer s = PMF.pure (a, s) := rfl
@[simp] theorem answeredBy_pure (a : α) (s : σ) : (pure a : RandomizedOracleAlgorithm α).answeredBy answer s = PMF.pure (a, s) := rfl
theorem answeredBy_query (x : BitString) (k : Digest → RandomizedOracleAlgorithm α) (s : σ) :
    (query x k).answeredBy answer s = (answer s x).bind fun r => (k r.1).answeredBy answer r.2 := rfl
theorem answeredBy_sample (b : ℕ) (k : Fin (b + 1) → RandomizedOracleAlgorithm α) (s : σ) :
    (sample b k).answeredBy answer s = (PMF.uniformOfFintype (Fin (b + 1))).bind fun d => (k d).answeredBy answer s := rfl

theorem answeredBy_bind (k : α → RandomizedOracleAlgorithm β) : ∀ (x : RandomizedOracleAlgorithm α) (s : σ),
    (x.bind k).answeredBy answer s = (x.answeredBy answer s).bind fun r => (k r.1).answeredBy answer r.2
  | .done a, s => (PMF.pure_bind (a, s) fun r => (k r.1).answeredBy answer r.2).symm
  | .query x next, s => by
    show (answer s x).bind (fun r => ((next r.1).bind k).answeredBy answer r.2) = ((answer s x).bind _).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun r => answeredBy_bind k (next r.1) r.2)
  | .sample b next, s => by
    show (PMF.uniformOfFintype _).bind (fun d => ((next d).bind k).answeredBy answer s) = ((PMF.uniformOfFintype _).bind _).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun d => answeredBy_bind k (next d) s)

end

theorem bind_congr_support {α β : Type} {p : PMF α} {k k' : α → PMF β} (h : ∀ a ∈ p.support, k a = k' a) : p.bind k = p.bind k' := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

end VerifiableInference
