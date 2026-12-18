-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Argument
import Statements.Surface.Encodings
import Statements.Compiled

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Holographic IOPs.** The _IOP_ $\Pi$ of a protocol is a holographic interactive oracle proof for two committed secrets. It doesn't query the hash function (`Hash`). It consists of the following, where $\mathbb B = \{0, \dots, 255\}$ is the set of bytes, $a \in \{1, 2\}$ is a proof attempt, $x \in \mathbb{N}^*$ a prompt and $y \in \mathbb{N}^*$ an output. A prompt is without a score unless one is named, and $\mathsf{sc} \| x$ is $x$ with the score $\mathsf{sc} \in \mathbb N$ in front.

A list of names in $\mathbb B^*$. The verifier first sends a public _random string_ $\Sigma \in (\mathbb B^*)^*$, with one entry for each name.
Sets $W$ of _weights_ $w$ and $G$ of _safeguards_ $g$, with encodings $S$ of $W$ and $S'$ of $G$ in these roles (`Encoding`, `Role`). Each encoding has a working copy, out-of-domain samples, a commit IOP and a link IOP.
Requests are proved in batches, each with a _batch layout_ $p$ from a given set. A predicate $\mathsf{WF}(x, y)$ says that $(x, y)$ is _well formed_. Each $p$ has

- a _batch label_ $\mathsf{lab}_p \in \mathbb B^*$ and _layout bytes_ $\bar p \in \mathbb B^*$;
- a number $N_p \in \mathbb{N}$ of _slots_, a set of lists of pairs $(x, y)$ that _can form a batch_, and a set of prompts with scores $\mathsf{sc} \| x$ that are _allowed_.

A list $(I_0, \dots, I_{n-1})$ of $n \in \mathbb{N}$ indices (`PublicIndex`), and a position $i(p) \in \mathbb{N}$ for each $p$.
The _online IOP_ is meant to show that the outputs of a batch are valid for the weights that the working copy encodes. For each $p$ and $a$, its verifier (`Verifier`) is $V_p^a(\Sigma, \sigma, \sigma', \sigma_I)$, for out-of-domain samples $\sigma, \sigma'$ of both working copies and $\sigma_I$ of the index. It accepts with a _batch result_ $z$ from a given set.
A predicate $\mathsf{Acc}_p^a(z, j, \mathsf m, \mathsf{sc} \| x, y)$, by which the verifier for slot $j \in \mathbb N$ accepts $z$ for its prompt with score, its output $y$ and its _request mask_ $\mathsf m \in \mathbb B^*$. A map $\mathsf{Read}_p^a(z, j, \mathsf m') \in \mathbb{N} \cup \{\bot\}$, which reads _safeguard bits_, encoded as a number, off slot $j$ with the _safeguard-bit mask_ $\mathsf m' \in \mathbb B^*$. A length $l_p \in \mathbb{N}$ of these _slot masks_.
The _index of a batch layout_ $p$ is $I_{i(p)}$ if $i(p) < n$, and $\bot$ otherwise. The _secrets_ are the pairs $(w, g) \in W \times G$. -/
structure HolographicIOP where
  randomString : List Bytes
  (Weights Safeguard : Type)
  weights : Encoding .weights Weights
  safeguard : Encoding .safeguard Safeguard
  BatchLayout : Type
  maxBatchSize : BatchLayout → ℕ
  (batchLabel layoutBytes : BatchLayout → Bytes)
  WellFormed : (prompt output : List Token) → Prop
  Admitted : BatchLayout → List (List Token × List Token) → Prop
  Allows : BatchLayout → (prompt : List Token) → Prop
  indices : List PublicIndex
  indexOf : BatchLayout → ℕ
  BatchResult : Type
  onlineBatch : BatchLayout → (second : Bool) → (string : List Bytes) →
    (sample sample' indexSample : Bytes) → Verifier BatchResult
  maskLength : BatchLayout → ℕ
  acceptsSlot : BatchLayout → (second : Bool) → BatchResult → (slot : ℕ) →
    (mask : Bytes) → (prompt output : List Token) → Prop
  readBits : BatchLayout → (second : Bool) → BatchResult → (slot : ℕ) →
    (mask : Bytes) → Option ℕ
def HolographicIOP.index (P : HolographicIOP) (p : P.BatchLayout) :
    Option PublicIndex :=
  P.indices[P.indexOf p]?
abbrev HolographicIOP.Secrets (P : HolographicIOP) : Type :=
  ForBoth P.Weights P.Safeguard

/-! **The honest provers of an IOP.** The _honest provers_ $\Phi$ of an IOP $\Pi$ (`HolographicIOP`) consist of the following, where $w$, $g$ and $p$ range over the weights, safeguards and batch layouts of $\Pi$. Informally, a first proof attempt is meant to hide the secrets but can fail, and a second is meant to succeed always but needn't hide them.

Sets $\mathcal T, \mathcal T', \mathcal T''$ of _random tapes_, and randomized algorithms (`RandomizedAlgorithm`) that draw $\rho \in \mathcal T$ for the commitments, $\rho' \in \mathcal T'$ for a renewal of the working copies and, for each $p$, $\rho'' \in \mathcal T''$ for a batch. A map $\mathsf{join} : \mathcal T \times \mathcal T \to \mathcal T$ combines the tapes of two commit steps.
Encoding provers (`Committer`) $\mathsf{EP}(w, \rho, \rho')$ for the weights and $\mathsf{EP}'(w, g, \rho, \rho')$ for the safeguard, where $\rho' \in \mathcal T' \cup \{\bot\}$. At $\rho' = \bot$ they execute the commit IOP. Otherwise they have new working copies and execute the link IOP.
Online provers (`OnlineProver`) $\mathsf{OP}_p(w, g, \rho, \rho', \rho'', (x_j, y_j)_j)$, with $\rho'$ as before, for the list $(x_j, y_j)_j$ of the prompts $x_j$ with scores and the outputs $y_j$ of a batch. -/
structure HolographicIOP.Provers (P : HolographicIOP) where
  (Tape LinkTape BatchTape : Type)
  sampleTape : RandomizedAlgorithm Tape
  sampleLinkTape : RandomizedAlgorithm LinkTape
  sampleBatchTape : P.BatchLayout → RandomizedAlgorithm BatchTape
  joinTapes : Tape → Tape → Tape
  modelCommitter : P.Weights → Tape → Option LinkTape →
    Committer P.weights
  safeguardCommitter : P.Secrets → Tape → Option LinkTape →
    Committer P.safeguard
  onlineProver : P.BatchLayout → P.Secrets → Tape → Option LinkTape →
    BatchTape → List (List Token × List Token) → OnlineProver

end Statements.Surface
