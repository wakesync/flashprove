-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalTop
import Proofs.Facts.Causal
import Proofs.Facts.Rotations
import Proofs.Facts.Straight
import Proofs.Facts.Unused
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

/-! **The residual streams of the evaluation are causal.** In each of the four quantization schemes, take a network, a token sequence, a number $i$ of layers and a position $t$ of the token sequence. The residual stream after $i$ layers at $t$ (`KL.Eval.Network.streams`) is the same for the token sequence and for its first $t + 1$ tokens. -/
theorem evaluationIsCausal :
    ∀ S ∈ [Transformer.scheme, Hybrid.scheme, General.scheme, Bf16.scheme],
      ∀ (N : Network S) (text : List ℕ) i, ∀ t < text.length,
        N.streams text i t = N.streams (text.take (t + 1)) i t := by
  with_reducible_and_instances exact @Proved.evaluationIsCausal

/-! **Rotation tables in bounds are zero or near rotations.** Let $m \le 8192$. For a rotation $z$ and an amplitude $a$, let $T_t$ be the pair at position $t$ in the rotation table (`KL.Eval.angles`), read as a complex number.
Let $z$ and $a$ be in bounds for $m$ positions (`KL.Eval.RotationFits`). Then $T_t = 0$ for all $t < m$, or there are real numbers $A \ge 512$ and $\theta$ with $|T_t - A e^{i t \theta}| \le 4/5$ for all $t < m$.
Some $z$ and $a$ in bounds have $T_t = 512 \, i^t$ for all $t < m$. -/
theorem anglesAreRotations (m : ℕ) (few : m ≤ 8192) :
    let T (z : ℤ × ℤ) (a : ℤ) (t : ℕ) : ℂ :=
      let (cos, sin) := angles m z a t
      cos + sin * Complex.I
    (∀ z a, RotationFits m z a → (∀ t < m, T z a t = 0) ∨
      ∃ A θ : ℝ, 512 ≤ A ∧ ∀ t < m,
        ‖T z a t - A * Complex.exp (t * θ * Complex.I)‖ ≤ 4 / 5) ∧
    ∃ z a, RotationFits m z a ∧ ∀ t < m, T z a t = 512 * Complex.I ^ t := by
  with_reducible_and_instances exact @Proved.anglesAreRotations m few

/-! **Coded rows under the nonlinearity bound approximate linear maps.** Take a byte code with $r$ inputs of $b$ bits (`KL.Eval.Int.ByteCode`), and a width $D$ that $r$ divides. Take a vector $u$ that satisfies the nonlinearity bound with factor $\tau$ at this width (`KL.Eval.Int.ByteCode.Straight`). Let $s$ be $7040$, $6480$, $9856$ and $7968$ for code10x2, code9x3, code11x2 and code11x3. There are integers $a_c$ such that, for every vector $n$ of $D$ integers in $[0, 2^b)$ with byte vector $F$ (`KL.Eval.Int.ByteCode.bytes`),
$$\Big| 2^{b-1} \langle F, u \rangle - \sum_{c < D} a_c \, (n_c - 2^{b-1}) \Big| \le (D / r)\, \tau s.$$ -/
theorem codedRowsAreNearLinear (code : Int.ByteCode) (D τ : ℕ)
    (divides : code.tables.length ∣ D) (u : ℕ → ℤ)
    (straight : code.Straight D τ u) :
    let b := code.bits
    let s : ℤ := match code with
      | .code10x2 => 7040 | .code9x3 => 6480
      | .code11x2 => 9856 | .code11x3 => 7968
    ∃ a : ℕ → ℤ, ∀ n : ℕ → ℤ, (∀ c < D, n c ∈ Ico 0 (2 ^ b)) →
      let F := code.bytes D n
      |2 ^ (b - 1) * dot F.size F u -
        ∑ c ∈ range D, a c * (n c - 2 ^ (b - 1))| ≤
        code.places D * τ * s := by
  with_reducible_and_instances exact @Proved.codedRowsAreNearLinear code D τ divides u straight

/-! **Unused tokens have low logits, and the noise is bounded.** Take a member of a parsed class definition (`KL.Eval.IsMember`) and its model behavior (`KL.Eval.eval`). In int_transformer, let its range rules be those of `commit_proof` (`KL.Eval.Transformer.InBounds`). In bf16, let the upper bound of `d_model` be at most $2^{15}$ in every model block of the parsed class definition.
Token $0$ isn't unused. Take a token sequence and two tokens of the vocabulary, $u$ unused and $v$ not. After the token sequence, the logit of $v$ exceeds that of $u$ by at least $2^{15}$.
At every seed, position and token, the noise (`KL.Eval.noiseAt`) under a temperature $\tau$ is at most $25552 \, \tau / 256$. -/
theorem unusedTokensHaveLowLogits (spec : KL.Dsl.Spec) (M : LanguageModel)
    (member : IsMember spec M)
    (committed : ∀ N, M = .transformer N → ¬ N.ends.keygen)
    (narrow : ∀ N, M = .bf16 N →
      ∀ family ∈ spec.families, family.width.most ≤ 2 ^ 15) :
    let R := eval spec M
    (¬ R.unused 0 ∧ ∀ text, ∀ u < R.vocab, ∀ v < R.vocab,
      R.unused u → ¬ R.unused v →
        R.logits text u + 2 ^ 15 ≤ R.logits text v) ∧
    ∀ seed τ t u, noiseAt seed τ t u ≤ 25552 * τ / 256 := by
  with_reducible_and_instances exact @Proved.unusedTokensHaveLowLogits spec M member committed narrow

end Statements
