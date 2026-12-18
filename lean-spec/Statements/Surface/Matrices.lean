-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Compiler
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The encoding of all matrices.** Take a matrix size $(m, c, c_0)$, of $m$ rows, $c$ columns and $c_0$ skipped columns, and a matrix $X = (X_{ab})_{a, b \in \mathbb N}$ (`MatrixSize`). The _row evaluations_ of $X$ at a scalar $y$ (`Scalar`) from a column $j \in \mathbb N$ on are
$$\mathsf{row}_j(X, y) = \Bigl(\sum_{j \le b < c} X_{ab}\, y^b\Bigr)_{0 \le a < m},$$
written in $16$ bytes each (`littleEndian`).

An encoding $S$ (`Encoding`) and the matrix size give an _encoding of all matrices_, whose secrets are the matrices $X$. It uses no randomness and otherwise differs from $S$ in two ways.

- For $i \in \mathbb N$, let $y_i$ be point $i$ of the code (`codePoint`). Symbol $i$ of the codeword of $X$ is $\mathsf{row}_0(X, y_i)$.
- For a byte string, let $z$ and $z'$ be its first $16$ bytes and the rest, read as little-endian values (`number`) modulo the prime of `modulus`. The honest evaluations at it are $\mathsf{row}_{c_0}(X, z) \,\|\, \mathsf{row}_{c_0}(X, z')$. -/
def Encoding.ofMatrices {role Secret} (S : Encoding role Secret)
    (size : MatrixSize) : Encoding role (ℕ → ℕ → Scalar) :=
  let values (M : ℕ → ℕ → Scalar) (j : ℕ) (x : Scalar) : Bytes :=
    let value (r : ℕ) :=
      littleEndian 16 (∑ k ∈ .Ico j size.columns, M r k * x ^ k).val
    (List.range size.rows).flatMap value
  { S with
    EncodingRandomness := Unit
    encode _ M _ i := values M 0 (codePoint i)
    honestOutOfDomainAnswer _ M _ point :=
      values M size.skipped (number (point.take 16) : ℕ) ++
        values M size.skipped (number (point.drop 16) : ℕ) }

/-! **Secrets encoded as a matrix.** Let $S$ be an encoding (`Encoding`) and $S'$ its encoding of all matrices (`Encoding.ofMatrices`), for a given matrix size. At a random string $\Sigma$, a secret $u$ with randomness $\omega$ is _encoded as_ a matrix $X$ (`MatrixSize`), written $(u, \omega) \mapsto_\Sigma X$, if its codeword and honest evaluations in $S$ are those of $X$ in $S'$. -/
def Encoding.HasMatrix {role Secret} (S : Encoding role Secret)
    (size : MatrixSize) (secret : Secret) (randomness : S.EncodingRandomness)
    (M : ℕ → ℕ → Scalar) (string : List Bytes) : Prop :=
  let S' := S.ofMatrices size
  S.encode string secret randomness = S'.encode string M () ∧
    S.honestOutOfDomainAnswer string secret randomness =
      S'.honestOutOfDomainAnswer string M ()

/-! **Knowledge soundness with an unbounded extractor, for commit strings on matrices.** Take an IOP $\Pi$ (`HolographicIOP`), an encoding $S$ (`Encoding`), a matrix size (`MatrixSize`), a map $\mathsf{val}$ on the secrets $u$ of $S$ and an extractor $\mathcal E$, which maps a commitment and a trace to a value or $\bot$. For randomness $\omega$ and a matrix $X$, write $(u, \omega) \mapsto X$ if $u$ with $\omega$ is encoded as $X$ at every random string (`Encoding.HasMatrix`). The commit strings are _knowledge sound on matrices_ with $\mathcal E$ and error $\varepsilon$, a function of two query bounds, if the following holds for all query bounds $t_{\mathcal C}$, $t_{\mathcal P}$ and adversaries (`StatefulAdversary`) with a $t_{\mathcal C}$-query cheating committer $\tilde{\mathcal C}$ and a $t_{\mathcal P}$-query cheating prover $\tilde{\mathcal P}$.
The algorithms run as follows, with a hash function $H$.

1. The indexer of $\Pi$ (`HolographicIOP.generateKeys`) makes keys $K$.
2. The trace $\mathsf{tr}$ records the queries and answers of steps 1 and 2 (`afterIndexer`). In step 2, the cheating committer starts from $K$, names a commitment $C$, and hands a state $\mathsf{st}$ on.
3. Given $\mathsf{st}$, the cheating prover returns a commit key $\mathsf{ck}$, a commit string $\mathsf{cs}$ (`Encoding.split`), a matrix $X$ and a table of salts $T$ (`Salts`).

The adversary _wins_ if $\mathsf{cs}$ with $\mathsf{ck}$ passes for $C$ (`HolographicIOP.acceptsCommitString`), $C$ is the commitment (`HolographicIOP.commit`) to $X$ with $T$ in the encoding of all matrices (`Encoding.ofMatrices`), and no $u$, $\omega$ have $\mathcal E(C, \mathsf{tr}) = \mathsf{val}(u)$ and $(u, \omega) \mapsto X$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`). -/
def HolographicIOP.IsKnowledgeSoundOnMatrices (P : HolographicIOP)
    {role Secret Value} (S : Encoding role Secret) (size : MatrixSize)
    (value : Secret → Value)
    (extractor : Commitment → Trace → Option Value)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary : StatefulAdversary P.Keys Commitment tC
      (Bounded tP ((IndexKey × Bytes) × (ℕ → ℕ → Scalar) × Salts))),
    Pr (do
        let ((_, C, state), tr) ←
          (afterIndexer P.generateKeys adversary.firstStage).withTrace
        let (sent, M, salts) ← (adversary.secondStage state).val
        let accepted ← P.acceptsCommitString S C sent
        let recomputed ← P.commit (S.ofMatrices size) M ((), salts)
        pure (accepted = true ∧ recomputed = C ∧
          ¬ ∃ secret ρ, value secret ∈ extractor C tr ∧
            ∀ string, S.HasMatrix size secret ρ M string))
      ≤ ε tC tP

end Statements.Surface
