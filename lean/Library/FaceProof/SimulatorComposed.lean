-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/SimulatorComposed.lean: two lemmas on query bounds (QueryBound.mono', QueryBound.bind').
-/
import VerifiableInference.LabelledZeroKnowledgeTools
import FaceProof.CountGaps
import FaceProof.CompilerBase
import Face.CompilerService

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
open RandomizedOracleAlgorithm

variable {I J K : Interface} {Now Later α β σ : Type} (X : ServiceSimulator I Now Later) (a : Extension I J) (b : Extension J K)

variable {a b} {P A : Type} {c₁ : Carries I P A} {c₂ : Carries J P A} {c₃ : Carries K P A} {back : I.Mode → J.Mode}

theorem QueryBound.mono' : ∀ (x : RandomizedOracleAlgorithm α) {m n : ℕ}, m ≤ n → x.QueryBound m → x.QueryBound n
  | .done _, _, _, _, _ => by unfold QueryBound; trivial
  | .query _ _, 0, _, _, h => h.elim
  | .query _ next, _ + 1, _ + 1, le, h => fun d => QueryBound.mono' (next d) (Nat.le_of_succ_le_succ le) (h d)
  | .sample _ next, _, _, le, h => by unfold QueryBound at h ⊢; exact fun d => QueryBound.mono' (next d) le (h d)

theorem QueryBound.bind' {k : α → RandomizedOracleAlgorithm β} {n : ℕ} (h : ∀ r, (k r).QueryBound n) :
    ∀ (x : RandomizedOracleAlgorithm α) {m : ℕ}, x.QueryBound m → (x.bind k).QueryBound (n + m)
  | .done r, _, _ => QueryBound.mono' _ (Nat.le_add_right _ _) (h r)
  | .query _ _, 0, hx => hx.elim
  | .query _ next, _ + 1, hx => fun d => QueryBound.bind' h (next d) (hx d)
  | .sample _ next, _, hx => by
    unfold QueryBound at hx; unfold RandomizedOracleAlgorithm.bind QueryBound; exact fun d => QueryBound.bind' h (next d) (hx d)

end VerifiableInference
