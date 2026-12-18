-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
import Statements.Surface.Batches
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Index binding.** We call an argument (`IndexedArgument`) for a relation $R$ (`RelationOnWeights`) _index binding_, for an extractor $(\mathcal E, \mathcal E_{\mathsf w})$ (`IndexExtractor`) and an error $\varepsilon : \mathbb N^2 \to [0, \infty]$, under the condition below for all $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input and with these query bounds.
All algorithms query a hash function $H$.

1. The trace $\mathsf{tr}$ (`Trace`) records the queries and answers of this step, in which $\tilde{\mathcal C}$ names a verifier key $\mathsf{vk}$, and hands a state $\mathsf{st}$ on.
2. $\tilde{\mathcal P}$, given $\mathsf{st}$, returns an instance $x$ and a proof $\pi$. Its trace is $\mathsf{tr}'$.
3. The verifier decides on $\mathsf{vk}$, $x$ and $\pi$.

Let $i = \mathcal E(\mathsf{vk}, \mathsf{tr})$ and $u = \mathcal E_{\mathsf w}(\mathsf{vk}, \mathsf{tr}, x, \pi, \mathsf{tr}')$. The adversary _wins_ if the verifier accepts, and $i = \bot$ or $(i, x, u) \notin R$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`). -/
def _root_.Statements.IndexedArgument.IsIndexBinding {R Key Proof}
    (A : IndexedArgument R Key Proof)
    (extractor : IndexExtractor R Key Proof)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Unit Key tC (Bounded tP (R.Instance × Proof))),
    Pr (do
        let ((key, state), tr) ← (adversary.firstStage ()).val.withTrace
        let ((x, proof), tr') ← (adversary.secondStage state).val.withTrace
        let accepted ← A.verify key x proof
        pure (accepted = true ∧ ¬ ∃ i ∈ extractor.index key tr,
          R.Holds i x (extractor.witness key tr x proof tr')))
      ≤ ε tC tP

/-! **Index privacy.** An argument (`IndexedArgument`) for a relation $R$ (`RelationOnWeights`) is _index private_ by a simulator $\mathcal S$ (`IndexSimulator`) with error $\zeta : \mathbb N^2 \to [0, \infty]$ if the following holds.
Let $i$ be an index, and let an environment (`InstanceVerifier.steps`) pick only pairs $(x, u)$ of instance and witness with $(i, x, u) \in R$. Let $t, k \in \mathbb N$, and for each verifier key take a verifier that asks for proofs (`InstanceVerifier`) and makes at most $t$ queries (`InstanceVerifier.QueryBound`).
In the real experiment, the committer runs on $i$. The interaction of the verifier for its key, with $k$ proofs left and a view that has only this key, then uses uniform draws, the hash function and the prover.
In the simulated experiment, $\mathcal S$ takes the place of the committer, the hash function and the prover. It is given the public parameters of $i$, the number $k$ and the instances.
The statistical distance (`statisticalDistance`) of what the verifier sees in one experiment from what it sees in the other doesn't exceed $\zeta(t, k)$, and the trace in the simulated view is consistent with probability $1$ (`Trace.Consistent`). -/
def _root_.Statements.IndexedArgument.IsIndexPrivate {R Key Proof}
    (A : IndexedArgument R Key Proof)
    (simulator : IndexSimulator R Key Proof)
    (ζ : (t k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (i : R.Index) (environment : InstanceView Key R.Instance Proof →
      Option (R.Instance × R.Witness)),
    (∀ view x u, environment view = some (x, u) → R.Holds i x u) →
  ∀ (t k : ℕ) (verifier : Key → InstanceVerifier R.Instance Proof),
    (∀ key, (verifier key).QueryBound t) →
    let real := Prob do
      let (key, proverKey) ← A.commit i
      let draw (bound : ℕ) := RandomizedAlgorithm.sample bound .done
      let answer (_ : Unit) (input : BitString) := do
        pure (← RandomizedAlgorithm.query input .done, ())
      let prove (_ : Unit) x u := do pure (← A.prove proverKey x u, ())
      (verifier key).steps draw answer prove environment k { key } ()
    let simulated := PMF.toOuterMeasure do
      let (key, state) ← simulator.start (R.publicParameters i) k
      let draw (bound : ℕ) := PMF.uniformOfFintype (Fin (bound + 1))
      let simulate state x (_ : R.Witness) := simulator.simulateProof state x
      (verifier key).steps draw simulator.answerQuery simulate
        environment k { key } state
    statisticalDistance real simulated ≤ ζ t k ∧
      simulated {view | ¬ view.trace.Consistent} = 0

/-! **Zero-knowledge commit-and-prove arguments.** An argument (`IndexedArgument`) is a _zero-knowledge commit-and-prove argument_ with an extractor $\mathcal E$ (`IndexExtractor`), a simulator $\mathcal S$ (`IndexSimulator`) and errors $\alpha \in [0, \infty]$ and $\varepsilon, \zeta : \mathbb N^2 \to [0, \infty]$ if it is

- complete with error $\alpha$ (`IndexedArgument.Complete`),
- index binding with $\mathcal E$ and error $\varepsilon$ (`IndexedArgument.IsIndexBinding`), and
- index private by $\mathcal S$ with error $\zeta$ (`IndexedArgument.IsIndexPrivate`).

The notion is from further work of the authors of ePrint 2026/391 (personal communication; CREDITS.md). -/
def IsCommitAndProve {R Key Proof} (A : IndexedArgument R Key Proof)
    (extractor : IndexExtractor R Key Proof)
    (simulator : IndexSimulator R Key Proof)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  A.Complete α ∧ A.IsIndexBinding extractor ε ∧ A.IsIndexPrivate simulator ζ

/-! **The proof of a single request.** Take honest provers of an IOP (`HolographicIOP.Provers`), secrets, the random tape and the salts of the commitments, a batch layout $p$ and a request to prove $r$ (`ProofRequest`). The provers draw a random tape for a batch at $p$ and new salts of length $40$ in group $0$ (`drawSalts`). Under the proof-of-work fallback (`withWorkFallback`), they then compute their first commit outputs again (`HolographicIOP.Provers.State`), commit to the indices of the IOP (`HolographicIOP.generateKeys`), and prove $r$, with its score before its prompt, in a batch of its own at $p$ (`HolographicIOP.proveBatch`). The result is the index key of $p$, the commitment to the safeguard, the published proof strings (`Publication`) with the batch string, and the slot proof of slot $0$. -/
def HolographicIOP.Provers.proveAlone {P : HolographicIOP}
    (H : P.Provers) (secrets : P.Secrets) (drawn : H.Tape × Salts)
    (p : P.BatchLayout) (r : ProofRequest) :
    RandomizedAlgorithm
      (IndexKey × Commitment × SharedProof × SlotProof) := do
  let messages := [(r.score :: r.prompt, r.output)]
  let τ ← H.sampleBatchTape p
  let salts ← drawSalts 40
  let first ← H.commitModel secrets.weights drawn
  let ⟨_, ρ, _, _, outputs⟩ ← H.commitSafeguard secrets.safeguard first
  let index := (← withWorkFallback P.indexer) p
  let (batch, parts) ← withWorkFallback (P.proveBatch p index outputs
    messages (H.onlineProver p secrets ρ none τ messages) salts)
  pure (index.key, outputs.safeguard.commitment,
    { publishedStrings none outputs with batch }, parts 0)

/-! **An IOP as a commit-and-prove argument.** Let $\Pi$ be an IOP (`HolographicIOP`), $\mathsf{Val}$ a condition on secrets and a request to prove, and $\Phi$ honest provers (`HolographicIOP.Provers`). They give the following argument (`IndexedArgument`).

An index is a pair $(w, g)$ of weights and a safeguard, and an instance a pair $(p, r)$ of a batch layout and a request to prove (`ProofRequest`). Witnesses and public parameters are trivial, and $\ast$ is the witness. Let $r$ have prompt $x$ and output $y$. Then $p$ _supports_ $r$ if $(x, y)$ is well formed for $\Pi$ and can form a batch alone at $p$, as in `HolographicIOP.compile`. The relation $\mathcal R$ is given by
$$((w, g), (p, r), \ast) \in \mathcal R \iff p \text{ supports } r \wedge \mathsf{Val}((w, g), r).$$
The committer draws a random tape $\rho$ and a table $T$ of salts, as the step $\mathsf{Draw}$ does (`HolographicIOP.Provers.State`). Let $C$, $C'$ be the commitments to $w$ and $g$ (`HolographicIOP.commit`) with the randomness in the openings of `HolographicIOP.Provers.compile`. The verifier key is $(C, C')$ and the prover key $((w, g), \rho, T)$.
$\Phi$ proves $r$ alone at $p$ (`HolographicIOP.Provers.proveAlone`). A proof $(\mathsf{ik}, D', \Psi, \sigma)$ has an index key, a commitment, a proof-string tuple (`HolographicIOP.checkBatch`) and a slot proof.
The verifier tests that $p$ supports $r$ and that $D' = C'$, and performs the full request check (`HolographicIOP.checkAll`) on $C$, $C'$, $r$, $(p, \mathsf{ik}, \Psi)$ and $\sigma$, under the proof-of-work fallback (`decides`). -/
def HolographicIOP.SupportsAlone (P : HolographicIOP) (p : P.BatchLayout)
    (r : ProofRequest) : Prop :=
  P.WellFormed r.prompt r.output ∧ P.Admitted p [(r.prompt, r.output)]
def HolographicIOP.Provers.commitAndProve {P : HolographicIOP}
    (H : P.Provers) (IsValid : P.Secrets → ProofRequest → Prop) :
    IndexedArgument
      { Index := P.Secrets
        Instance := P.BatchLayout × ProofRequest
        Witness := Unit, PublicParameters := Unit
        Holds | secrets, (p, r), _ => P.SupportsAlone p r ∧ IsValid secrets r
        publicParameters _ := () }
      (Commitment × Commitment)
      (IndexKey × Commitment × SharedProof × SlotProof) where
  ProverKey := P.Secrets × H.Tape × Salts
  commit (secrets : P.Secrets) := do
    let ρ ← H.sampleTape
    let salts ← drawSalts 32
    let first := H.modelCommitter secrets.weights ρ none
    let second := H.safeguardCommitter secrets ρ none
    let C ← P.commit P.weights secrets.weights (first.randomness, salts)
    let C' ← P.commit P.safeguard secrets.safeguard
      (second.randomness, laterSalts salts)
    pure ((C, C'), secrets, ρ, salts)
  prove
    | (secrets, drawn), (p, r), _ => H.proveAlone secrets drawn p r
  verify
    | (C, C'), (p, r), (key, named, shared, part) =>
      (decides (α := Unit) do
        guard (P.SupportsAlone p r)
        guard (named = C')
        P.checkAll C C' r ⟨p, key, shared⟩ part).toRandomized

/-! **The empty proof.** For a batch layout $p$ of an IOP (`HolographicIOP`), the _empty proof_ at $p$ has four parts: the proof (`HolographicIOP.checkBatch`) with $p$, empty keys, empty strings and no link proofs; the commitment whose bits are all $0$; the number $0$; and the slot proof (`HolographicIOP.checkSlot`) of two empty strings. -/
def HolographicIOP.noProof (P : HolographicIOP) (p : P.BatchLayout) :
    P.Proof × Commitment × ℕ × SlotProof :=
  let empty : SecretStrings := ⟨[], [], none, {}⟩
  let zeros (_ : Fin 256) := false
  (⟨p, {}, ⟨empty, empty, []⟩⟩, zeros, 0, [], [])

/-! **An IOP as an argument system of the first version.** Let $\Pi$ be an IOP (`HolographicIOP`), $\mathsf{Val}$ a condition on secrets and a request to prove, $\Phi$ honest provers (`HolographicIOP.Provers`), $\mathsf{sc}$ a score number (`KL.Eval.Score.number`) and $g$ a safeguard. Let $\operatorname{next}$ map weights and a list of tokens to a token or $\bot$, and let $\operatorname{lay}$ map a score number, a prompt and an output to a batch layout of $\Pi$. They give the following argument system (`FlashProve0160.ArgumentSystem`).

Oracle algorithms are copied step by step into the first version's types.
The weights are those of $\Pi$, and the next token is given by $\operatorname{next}$. Public parameters are trivial.
The committer runs $\mathsf{Draw}$ (`HolographicIOP.Provers.State`), which gives a random tape $\rho$ and salts $T$. It commits to the weights $w$ (`HolographicIOP.commit`) with $T$ and the encoder's randomness (`Committer`) of the encoding prover $\mathsf{EP}(w, \rho, \bot)$ of $\Phi$.
A proof is a tuple $(\pi, C', b, \sigma)$ of a proof for $\Pi$ (`HolographicIOP.checkBatch`), a commitment to a safeguard, a number that holds safeguard bits and a slot proof (`HolographicIOP.checkSlot`). For a prompt $x$, an output $y$ and $n \in \mathbb N$, let $r_n$ be the request to prove $(x, y, \mathsf{sc}, n)$ (`ProofRequest`). The prover takes
$$b^\ast = \min \{n \in \mathbb N : \mathsf{Val}((w, g), r_n)\}, \qquad \min \emptyset = 0,$$
and the batch layout $p = \operatorname{lay}(\mathsf{sc}, x, y)$. If $\mathsf{Val}((w, g), r_{b^\ast})$ holds and $(x, y)$ is well formed for $\Pi$, then $r_{b^\ast}$ is proved alone at $p$, for $(w, g)$, $\rho$ and $T$ (`HolographicIOP.Provers.proveAlone`), and $b = b^\ast$. Otherwise the result is the empty proof at $p$ (`HolographicIOP.noProof`).
Given a commitment $C$ and $x$, $y$, $(\pi, C', b, \sigma)$, the verifier performs the full request check (`HolographicIOP.checkAll`) on $C$, $C'$, $r_b$, $\pi$ and $\sigma$, under the proof-of-work fallback (`decides`). -/
def HolographicIOP.Provers.firstVersion {P : HolographicIOP} (H : P.Provers)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (nextToken : P.Weights → List Token → Option Token)
    (layout : (score : ℕ) → (prompt output : List Token) → P.BatchLayout)
    (score : ℕ) (g : P.Safeguard) : FlashProve0160.ArgumentSystem :=
  let randomized {α : Type} (A : RandomizedAlgorithm α) :
      FlashProve0160.RandomizedAlgorithm α :=
    let query input _ := FlashProve0160.RandomizedAlgorithm.query input
    let sample bound _ := FlashProve0160.RandomizedAlgorithm.sample bound
    A.rec .done query sample
  let deterministic {α : Type} (A : DeterministicAlgorithm α) :
      FlashProve0160.DeterministicAlgorithm α :=
    let query input _ := FlashProve0160.DeterministicAlgorithm.query input
    A.rec .done query
  { Weights := P.Weights
    nextToken
    PublicParameters := Unit, publicParameters _ := ()
    CommitmentRandomness := H.Tape × Salts
    sampleCommitmentRandomness := randomized H.draw
    commit
      | w, (ρ, salts) => deterministic <|
        P.commit P.weights w ((H.modelCommitter w ρ none).randomness, salts)
    Proof := P.Proof × Commitment × ℕ × SlotProof
    prove w ρ x y := randomized do
      let bits := sInf {n | IsValid (w, g) ⟨x, y, score, n⟩}
      let p := layout score x y
      if IsValid (w, g) ⟨x, y, score, bits⟩ ∧ P.WellFormed x y then
        let (key, C', shared, part) ←
          H.proveAlone (w, g) ρ p ⟨x, y, score, bits⟩
        pure (⟨p, key, shared⟩, C', bits, part)
      else pure (P.noProof p)
    verify
      | C, x, y, (proof, C', bits, part) => deterministic <|
        decides (P.checkAll C C' ⟨x, y, score, bits⟩ proof part) }

end Statements.Surface
