-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueIndex.lean: an argument with a committer and a prover of its own for each index. -/
import KL.LinkTop
namespace KL
open CommitAndProve VerifiableInference.WithLinks
variable {I X W PP IVK Pf : Type} {K : I → Type} (A : ∀ i, Argument 256 I X W IVK (K i) Pf) (V : IVK → X → Pf → OracleAlgorithm 256 Bool)
/-- At each index C and P are those of that index's argument. -/
def byIndex : Argument 256 I X W IVK (Σ i, K i) Pf where
  C i := ((A i).C i).bind fun made => .pure (made.1, ⟨i, made.2⟩)
  P key := (A key.1).P key.2
  V := V
namespace ByIndex
theorem mapped {α β γ : Type} (f : α → β) (g : β → OracleAlgorithm 256 γ) : ∀ a : OracleAlgorithm 256 α, (a.bind fun x => .pure (f x)).bind g = a.bind fun x => g (f x)
  | .pure _ => rfl
  | .query q k => congrArg (OracleAlgorithm.query q) (funext fun r => mapped f g (k r))
  | .sample q k => congrArg (OracleAlgorithm.sample q) (funext fun r => mapped f g (k r))
theorem loop (Z i key) : ∀ U n v, realLoop (byIndex A V) Z ⟨i, key⟩ U n v = realLoop (A i) Z key U n v
  | .halt, _, _ => by simp only [realLoop]
  | .query _ k, _, _ | .sample _ k, _, _ => by simp only [realLoop, loop Z i key (k _)]
  | .request _, 0, _ => by simp only [realLoop]
  | .request k, _ + 1, _ => by simp only [realLoop, loop Z i key (k _ _)]; rfl
variable {A V} {R : IndexedRelation I X W PP}
theorem privacy {S ζ i Z} (k : PrivacyFor R (A i) S ζ i Z) : PrivacyFor R (byIndex A V) S ζ i Z := by
  have e U N : realExp (byIndex A V) U Z i N = realExp (A i) U Z i N := (mapped ..).trans (congrArg _ (funext fun _ => loop ..))
  unfold PrivacyFor at k ⊢; simp only [e]; exact k
theorem completeAt {i} (same : (A i).V = V) (x w) : completenessExp (byIndex A V) i x w = completenessExp (A i) i x w := by subst same; exact mapped ..
end ByIndex
end KL
