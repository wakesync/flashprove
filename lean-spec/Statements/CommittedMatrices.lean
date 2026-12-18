-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Core
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Codes for matrices.** Here a _matrix_ is a family $M = (M_{rk})_{r, k \in \mathbb N}$ of scalars (`Scalar`). A _code for matrices_ has numbers $m$ of rows, $n$ of columns and $n_0$ of skipped columns, and a map that gives each matrix its _tensors_ (`Tensors`). -/
structure MatrixCode where
  (rows columns skipped : ℕ)
  tensors : (ℕ → ℕ → Scalar) → Tensors

/-! **Row evaluations of a matrix.** The _row evaluations_ of $M$ at a scalar $x$ from column $j$ on are the sums $\sum_{j \le k < n} M_{rk} x^k$ for $r = 0, \dots, m - 1$, written in $16$ bytes each (`littleEndian`). -/
def MatrixCode.values (code : MatrixCode) (M : ℕ → ℕ → Scalar)
    (j : ℕ) (x : Scalar) : Bytes :=
  (List.range code.rows).flatMap fun r =>
    littleEndian 16 (∑ k ∈ .Ico j code.columns, M r k * x ^ k).val

/-! **An encoding on matrices.** An encoding $S$ (`Encoding`) and a code for matrices give an encoding of all matrices, which uses no randomness and otherwise differs from $S$ in two ways.

- Symbol $i$ of the codeword of $M$ consists of the row evaluations of $M$ (`MatrixCode.values`) at point $i$ of the code (`codePoint`) from column $0$ on.
- The honest evaluations at a byte string are the row evaluations of $M$ from column $n_0$ on at two scalars, one after the other. The scalars are the first $16$ bytes and the rest, read as little-endian values modulo $q$ (`number`). -/
def Encoding.onMatrices {Secret : Type} (S : Encoding Secret)
    (code : MatrixCode) : Encoding (ℕ → ℕ → Scalar) :=
  { S with
    EncodingRandomness := Unit
    encode _ M _ i := code.values M 0 (codePoint i)
    honestOutOfDomainAnswer _ M _ point :=
      code.values M code.skipped (number (point.take 16) : ℕ) ++
        code.values M code.skipped (number (point.drop 16) : ℕ) }

/-! **Secrets encoded as a matrix.** At a random string (`Encoding`), a secret with randomness is _encoded as_ $M$ if it has the codeword and the honest evaluations that $M$ has in the encoding on matrices. -/
def Encoding.EncodesAs {Secret : Type} (S : Encoding Secret)
    (code : MatrixCode) (string : List Bytes) (secret : Secret)
    (randomness : S.EncodingRandomness) (M : ℕ → ℕ → Scalar) : Prop :=
  let S' := S.onMatrices code
  S.encode string secret randomness = S'.encode string M () ∧
    S.honestOutOfDomainAnswer string secret randomness =
      S'.honestOutOfDomainAnswer string M ()

/-! **Commit strings passing on a matrix.** A commit string with a commit key _passes on_ $M$ for a digest if it passes for the digest (`Encoding.passes`), and $M$ with given salts opens the digest in the encoding on matrices (`Encoding.scheme`). -/
def Encoding.passesOn {Secret : Type} (S : Encoding Secret)
    (code : MatrixCode) (ofSafeguard : Bool)
    (drawString : DeterministicAlgorithm (List Bytes)) (C : Commitment) :
    (IndexKey × Bytes) × (ℕ → ℕ → Scalar) × Salts →
      DeterministicAlgorithm Bool
  | ((key, proofString), M, salts) => do
    pure ((← S.passes ofSafeguard drawString C (key, proofString)) &&
      (← ((S.onMatrices code).scheme ofSafeguard drawString).opens
        key (C, []) M ((), salts)))

end Statements
