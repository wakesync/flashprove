-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Joint
import Statements.Surface.Twins
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Restricted provers.** _Restricted provers_ for an IOP (`HolographicIOP`) are honest provers $\Phi$ (`HolographicIOP.Provers`) with a _provability condition_, a predicate $\mathsf{Pvb}(x, p, u)$ on secrets $x$, a batch layout $p$ and a list $u$ of requests to prove (`ProofRequest`). If it holds, $u$ is _provable_ for $x$ at $p$. _Specified restricted provers_ are a pair $(\mathcal R, \mathsf{Nar})$ of a set $\mathcal R$ of restricted provers and a predicate $\mathsf{Nar}(x, p, u)$ on the same arguments, which says that $u$ is a _narrow batch_ for $x$ at $p$. -/
structure RestrictedProvers (P : HolographicIOP)
    extends HolographicIOP.Provers P where
  Provable : P.Secrets → P.BatchLayout → List ProofRequest → Prop
structure SpecifiedRestrictedProvers (P : HolographicIOP) where
  provers : Set (RestrictedProvers P)
  Narrow : P.Secrets → P.BatchLayout → List ProofRequest → Prop

/-! **Linked provers.** Let $l \in \mathbb N$. Take IOPs $\Pi_0, \dots, \Pi_l$ (`HolographicIOP`), each $\Pi_i$ with an IOP $\tilde\Pi_i$, meant to be that of a same-weights protocol (`ExplicitSameWeights`). _Linked provers_ $J$ are joint provers (`JointProvers`) for the $\Pi_i$ with the following, where algorithms query the hash function $H$.

- A set of random tapes, and an algorithm $\mathsf D$. Given _reference weights_ $g^\star$, a safeguard of $\tilde\Pi_0$, it draws an encoding prover $\mathsf{EP}$ (`Committer`) for the encoding of such safeguards and a tape $\rho^\star$, written $(\mathsf{EP}, \rho^\star) \gets \mathsf D^H(g^\star)$.
- For each $i$, a batch layout $p_i$ of $\tilde\Pi_i$ and an algorithm $\mathsf D_i$. Given secrets $x$ of $\Pi_i$, a random tape $\rho$ of its provers for the commitments, $g^\star$ and $\rho^\star$, it draws an online prover $\mathsf{OP}$ (`OnlineProver`), written $\mathsf{OP} \gets \mathsf D_i^H(x, \rho, g^\star, \rho^\star)$.
- For each $i$, a provability condition $\mathsf{Pvb}_i$ for $\Pi_i$ (`RestrictedProvers`). -/
structure LinkedProvers {n : ℕ} (P T : Fin (n + 1) → HolographicIOP)
    extends JointProvers P where
  Tape : Type
  committer : (T 0).Safeguard →
    RandomizedAlgorithm (Committer (T 0).safeguard × Tape)
  onlineProver : ∀ i, (P i).Secrets → (provers i).Tape → (T 0).Safeguard →
    Tape → RandomizedAlgorithm OnlineProver
  batchLayout : ∀ i, (T i).BatchLayout
  Provable : ∀ i,
    (P i).Secrets → (P i).BatchLayout → List ProofRequest → Prop

/-! **The linked batch prover.** Let $J$ be linked provers (`LinkedProvers`) with $l \in \mathbb N$ and, for $i \le l$, IOPs $\tilde\Pi_i$, batch layouts $p_i$, algorithms $\mathsf D, \mathsf D_i$ and provability conditions $\mathsf{Pvb}_i$. Let $Z$ be their staggered batch prover (`staggeredProver`) for given conditions on requests and proof bounds, and all joint secrets $x = (x_i)_i$. Let $f$ be a map on algorithms, the identity unless one is given. The _linked batch prover_ is a prover with a state (`StatefulProver`) with the keys, witnesses and proofs of $Z$. An instance is one of $Z$, or a _same-weights step_ $i \le l$.

Its secrets lie in a given set of pairs $(x, g^\star)$, with a safeguard $g^\star$ of $\tilde\Pi_0$. It starts as $Z$ on $x$.
An instance of $Z$ has to be admitted by $Z$ after the earlier instances of $Z$, and at a batch step of batch prover $i$, with batch layout $p$ and list $u$ of requests, $\mathsf{Pvb}_i(x_i, p, u)$ has to hold. Each same-weights step is admitted once.
$Z$ answers its instances. A same-weights step $i$ is answered as follows, with the hash function $H$, and $\bar H$ for $H$ under the proof-of-work fallback (`withWorkFallback`).

1. Batch prover $i$ is started as in $Z$, if not yet, with publication $\mathsf{pub}_i$. Its first memory has the secrets $x_i$, a random tape $\rho_i$ and the commit output $O_i$ of its weights.
2. Let algorithm $A$ draw an encoding prover and a tape $(\mathsf{EP}, \rho) \gets \mathsf D^H(g^\star)$ and salts $T$ (`drawSalts`, $32$ bytes in group $0$). Under $\bar H$ it computes the commit output $O$ of $g^\star$ with a commit proof (`Encoding.commitOutput`), from $\mathsf{EP}$, the empty random string and $T$ as both tables of salts. It returns $(O, \rho)$. The first same-weights step keeps $(O^\star, \rho^\star) \gets f(A)^H$, and later ones reuse this pair.
3. It draws an online prover $\mathsf{OP} \gets \mathsf D_i^H(x_i, \rho_i, g^\star, \rho^\star)$ and salts ($40$ bytes in group $0$), and under $\bar H$ proves the empty request (`emptyRequest`), score first, as a batch of $\tilde\Pi_i$ at $p_i$ (`HolographicIOP.proveBatch`), from the empty committed index, $(O_i, O^\star)$ and $\mathsf{OP}$.
4. For the commitment $C^\star$ in $O^\star$, the slot proof $\sigma$ of slot $0$, and the first published proof strings $\Psi$ of $(O_i, O^\star)$ (`Publication`) with the batch string, it answers $(\mathsf{pub}_i, ((C^\star, \Psi), (\sigma)))$. -/
def linkedProver {n : ℕ} (P T : Fin (n + 1) → HolographicIOP)
    (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop)
    (bound : Fin (n + 1) → ProofBound) (H : LinkedProvers P T)
    (secrets : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard))
    (run : RandomizedAlgorithm (CommitOutput × H.Tape) →
      RandomizedAlgorithm (CommitOutput × H.Tape) := id) :
    StatefulProver (∀ i, (P i).Keys) Unit
      ((Fin (n + 1) ⊕ Σ i, DisclosedStep (P i)) ⊕ Fin (n + 1))
      (Publication × StepAnswer) :=
  let Z := staggeredProver P IsValid bound H.toJointProvers .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := Z.State × (T 0).Safeguard × Option (CommitOutput × H.Tape)
    start
      | keys, ⟨(x, m), _⟩ => do
        let (_, state) ← Z.start keys ⟨x, trivial⟩
        pure ((), state, m, none)
    Admits
      | ⟨(x, _), _⟩, earlier, .inl step, requests =>
        Z.Admits ⟨x, trivial⟩ (earlier.filterMap Sum.getLeft?) step requests ∧
        ∀ i p shown, step = .inr ⟨i, .prove p shown⟩ →
          H.Provable i (x i) p requests
      | _, earlier, .inr i, _ => .inr i ∉ earlier
    prove
      | keys, (state, m, reference), .inl step, requests => do
        let (answer, state) ← Z.prove keys state step requests
        pure (answer, state, m, reference)
      | _, ((x, shared, first, latest), m, reference), .inr i, _ => do
        let made ←
          (first i).elim ((H.provers i).start (x i) (H.use shared i)) pure
        let reference ← reference.elim (run do
          let (committer, ρ) ← H.committer m
          let salts ← drawSalts 32
          pure (← withWorkFallback ((T 0).safeguard.commitOutput
            (linking := false) [] m committer salts salts), ρ)) pure
        let ((published, initial), output, ρ) := (made, reference)
        let (own, _) := initial
        let outputs := (own.outputs.weights, output)
        let online ← H.onlineProver i own.secrets own.tape m ρ
        let r := emptyRequest
        let (batch, part) ← withWorkFallback ((T i).proveBatch
          (H.batchLayout i) {} outputs [(r.score :: r.prompt, r.output)]
          online (← drawSalts 40))
        pure ((published, (output.commitment,
            { publishedStrings none outputs with batch }), [part 0]),
          (x, shared, Function.update first i made, latest), m, reference) }

/-! **Protocols in linked use.** Let $l \in \mathbb N$, and let $\nu_0, \dots, \nu_l$ be names of published protocols, not necessarily distinct (`ProtocolName`). Let $\nu_i$ have the proof bound $(\bar{\mathsf b}_{i,\mathsf{bat}}, \bar{\mathsf b}_{i,\mathsf{link}})$ (`ProofBound`), and write $\nu \sim \nu'$, or $\nu \sim' \nu'$, if names $\nu, \nu'$ share the weights, or the safeguard. Let each $i$ have a further proof bound $(\mathsf b_{i,\mathsf{bat}}, \mathsf b_{i,\mathsf{link}})$ and numbers $d_i, d'_i \in \mathbb N$ for its commitments to weights and to the safeguard. Let $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$, the number of working copies. They are _in linked use_ if $l < 16$ and for all $i, j \le l$
$$\begin{array}{l} \nu_i \sim \nu_0, \quad \mathsf b_{i,\mathsf{bat}} + 3 \le \bar{\mathsf b}_{i,\mathsf{bat}}, \quad m \le \bar{\mathsf b}_{i,\mathsf{link}} + 1, \\ d'_i = d'_j \Rightarrow \nu_i \sim' \nu_j. \end{array}$$ -/
def ProtocolName.RunLinked {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) : Prop :=
  last < 16 ∧
  (∀ i, (name i).Shares (name 0) .weights ∧
    (bound i).batches + 3 ≤ (name i).claim.bound.batches ∧
    ∑ j, ((bound j).links + 1) ≤ (name i).claim.bound.links + 1) ∧
  ∀ i j, (number i).safeguard = (number j).safeguard →
    (name i).Shares (name j) .safeguard

end Statements.Surface
