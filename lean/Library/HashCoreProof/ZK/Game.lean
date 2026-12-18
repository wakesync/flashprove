-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/ZK/Game.lean: programs with salted commitments, run with real hashing or with fresh
labels that enter the table only when they are opened. The two runs are close.
-/
import HashCoreProof.ZK.Lazy

noncomputable section
open scoped ENNReal Classical
namespace HashCore.ZK
open Prob VerifiableInference

/-- A program. com i x commits the input x s for the secret salt s of index i, and opn i x l
shows that salt, x and l being the input and the digest of com i. set x d gives x the answer d,
unless it has one. -/
inductive G (ι S α : Type) : Type where
  | done (a : α)
  | ask (x : BitString) (k : Digest → G ι S α)
  | sample (b : ℕ) (k : Fin (b + 1) → G ι S α)
  | com (i : ι) (x : S → BitString) (k : Digest → G ι S α)
  | opn (i : ι) (x : S → BitString) (l : Digest) (k : S → G ι S α)
  | set (x : BitString) (d : Digest) (k : G ι S α)

variable {ι S α β : Type}

namespace G
def bind : G ι S α → (α → G ι S β) → G ι S β
  | done a, f => f a
  | ask x k, f => ask x fun d => bind (k d) f
  | sample b k, f => sample b fun d => bind (k d) f
  | com i x k, f => com i x fun d => bind (k d) f
  | opn i x l k, f => opn i x l fun d => bind (k d) f
  | set x d k, f => set x d (bind k f)

/-- An oracle algorithm as a program. -/
def emb : ROA α → G ι S α
  | .done a => done a
  | .query x k => ask x fun d => emb (k d)
  | .sample b k => sample b fun d => emb (k d)

/-- Gives x the answer l, unless it has one. -/
def prog (T : Ans) (x : BitString) (l : Digest) : Ans :=
  if T x = none then Function.update T x (some l) else T

/-- The run with labels, at salts σ. -/
def ideal (σ : ι → S) : G ι S α → Ans → PMF (α × Ans)
  | done a, T => PMF.pure (a, T)
  | ask x k, T => (askL T x).bind fun z => ideal σ (k z.1) z.2
  | sample b k, T => (unif (Fin (b + 1))).bind fun d => ideal σ (k d) T
  | com _ _ k, T => (unif Digest).bind fun d => ideal σ (k d) T
  | opn i x l k, T => ideal σ (k (σ i)) (prog T (x (σ i)) l)
  | set x d k, T => ideal σ k (prog T x d)

/-- The run with real hashing against a table, at salts σ. -/
def lreal (σ : ι → S) : G ι S α → Ans → PMF (α × Ans)
  | done a, T => PMF.pure (a, T)
  | ask x k, T => (askL T x).bind fun z => lreal σ (k z.1) z.2
  | sample b k, T => (unif (Fin (b + 1))).bind fun d => lreal σ (k d) T
  | com i x k, T => (askL T (x (σ i))).bind fun z => lreal σ (k z.1) z.2
  | opn i _ _ k, T => lreal σ (k (σ i)) T
  | set x d k, T => lreal σ k (prog T x d)

end G

/-- What has been committed: the input and the digest of each index. -/
abbrev Coms (ι S : Type) := ι → Option ((S → BitString) × Digest)

end HashCore.ZK
