-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import KL.EvalTop
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

def Goal.evaluationIsCausal : Prop :=
    ∀ S ∈ [Transformer.scheme, Hybrid.scheme, General.scheme, Bf16.scheme],
      ∀ (N : Network S) (text : List ℕ) i, ∀ t < text.length,
        N.streams text i t = N.streams (text.take (t + 1)) i t

def Goal.anglesAreRotations : Prop :=
  ∀ (m : ℕ) (few : m ≤ 8192),
    let T (z : ℤ × ℤ) (a : ℤ) (t : ℕ) : ℂ :=
      let (cos, sin) := angles m z a t
      cos + sin * Complex.I
    (∀ z a, RotationFits m z a → (∀ t < m, T z a t = 0) ∨
      ∃ A θ : ℝ, 512 ≤ A ∧ ∀ t < m,
        ‖T z a t - A * Complex.exp (t * θ * Complex.I)‖ ≤ 4 / 5) ∧
    ∃ z a, RotationFits m z a ∧ ∀ t < m, T z a t = 512 * Complex.I ^ t

def Goal.codedRowsAreNearLinear : Prop :=
  ∀ (code : Int.ByteCode) (D τ : ℕ)
    (divides : code.tables.length ∣ D) (u : ℕ → ℤ)
    (straight : code.Straight D τ u),
    let b := code.bits
    let s : ℤ := match code with
      | .code10x2 => 7040 | .code9x3 => 6480
      | .code11x2 => 9856 | .code11x3 => 7968
    ∃ a : ℕ → ℤ, ∀ n : ℕ → ℤ, (∀ c < D, n c ∈ Ico 0 (2 ^ b)) →
      let F := code.bytes D n
      |2 ^ (b - 1) * dot F.size F u -
        ∑ c ∈ range D, a c * (n c - 2 ^ (b - 1))| ≤
        code.places D * τ * s

def Goal.unusedTokensHaveLowLogits : Prop :=
  ∀ (spec : KL.Dsl.Spec) (M : LanguageModel)
    (member : IsMember spec M)
    (committed : ∀ N, M = .transformer N → ¬ N.ends.keygen)
    (narrow : ∀ N, M = .bf16 N →
      ∀ family ∈ spec.families, family.width.most ≤ 2 ^ 15),
    let R := eval spec M
    (¬ R.unused 0 ∧ ∀ text, ∀ u < R.vocab, ∀ v < R.vocab,
      R.unused u → ¬ R.unused v →
        R.logits text u + 2 ^ 15 ≤ R.logits text v) ∧
    ∀ seed τ t u, noiseAt seed τ t u ≤ 25552 * τ / 256

end Statements
