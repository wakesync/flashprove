-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Protocols
import Statements.Batches

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Disclosed data of proving steps.** The _disclosed data_ of a step of a batch prover is a proving step (`ProvingStep`) whose key names are the batch layouts of an IOP (`HolographicIOP`) and whose requests are requests to prove (`ProofRequest`). It is written $\mathsf{renew}$ for a renewal step, and $(p, D)$ for a batch step with batch layout $p$ and list $D$ of disclosed requests with their slots. -/
abbrev DisclosedStep (P : HolographicIOP) : Type :=
  ProvingStep P.BatchLayout ProofRequest

/-! **What batch provers publish.** A batch prover publishes a _publication_ $((C, C'), \Psi)$: the commitments $C$ to the weights and $C'$ to the safeguard (`Commitment`, `ForBoth`) and a proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`). A _step response_ $((C', \Psi), (\sigma_1, \dots, \sigma_l))$ consists of a commitment to the safeguard, a proof-string tuple and a list of $l \in \mathbb N$ slot proofs $\sigma_j$ (`HolographicIOP.checkSlot`).

Let $O$ be a pair of commit outputs (`CommitOutput`), for the weights and for the safeguard, and $\Psi_0$ an earlier proof-string tuple or $\bot$. The _published proof strings_ $\mathsf{Pub}(\Psi_0, O)$ form a proof-string tuple with the working-copy strings of $O$ and an empty batch string. If $\Psi_0 = \bot$, the proof strings of $O$ are the commit strings, with the index keys of $O$, and there are no link proofs. Otherwise the commit strings and their index keys are those of $\Psi_0$, and the proof strings of $O$ are the link proofs. -/
abbrev Publication : Type := ForBoth Commitment × SharedProof
abbrev StepAnswer : Type := (Commitment × SharedProof) × List SlotProof
def publishedStrings (earlier : Option SharedProof)
    (outputs : ForBoth CommitOutput) : SharedProof :=
  let strings : Option SecretStrings → CommitOutput → SecretStrings
    | none, new => ⟨new.proof, new.copy, none, new.key⟩
    | some old, new => { old with copy := new.copy, link := some new.proof }
  ⟨strings (earlier.map (·.weights)) outputs.weights,
    strings (earlier.map (·.safeguard)) outputs.safeguard, []⟩

/-! **The memory and the start of a batch prover.** Fix honest provers of an IOP with their steps $\mathsf{Draw}$, $\mathsf{ComMod}$, $\mathsf{ComSg}$ (`HolographicIOP.Provers.State`). A batch prover's _memory_ is a pair $(\mathsf{st}, \Psi)$ of a state of these steps and the latest published proof strings.

Let $f$ be a function on random tapes with salts, the identity unless one is given, and $\mathsf{Pub}$ the published proof strings (`Publication`). At its _start_ on weights $w$ and a safeguard $g$, a batch prover computes
$$\begin{array}{l}
\theta \gets \mathsf{Draw}, \quad \mathsf{st}_0 \gets \mathsf{ComMod}(w, f(\theta)), \\
\mathsf{st} \gets \mathsf{ComSg}(g, \mathsf{st}_0), \quad \Psi := \mathsf{Pub}(\bot, O),
\end{array}$$
where $\theta$ is a random tape with salts, $\mathsf{st}_0$ a model state and $O$ the pair of commit outputs in $\mathsf{st}$. It publishes $((C, C'), \Psi)$, with the commitments $C$ to weights and $C'$ to the safeguard in $O$, and its memory is $(\mathsf{st}, \Psi)$. -/
abbrev HolographicIOP.Provers.Memory {P : HolographicIOP} (H : P.Provers) :
    Type :=
  H.State × SharedProof
def HolographicIOP.Provers.start {P : HolographicIOP} (H : P.Provers)
    (x : P.Secrets) (adjust : H.Tape × Salts → H.Tape × Salts := id) :
    RandomizedAlgorithm (Publication × H.Memory) := do
  let first ← H.commitModel x.weights (adjust (← H.draw))
  let state ← H.commitSafeguard x.safeguard first
  let (made, made') := state.outputs
  let published := publishedStrings none state.outputs
  pure (((made.commitment, made'.commitment), published), state, published)

/-! **The batch prover.** Let $\Pi$ be an IOP (`HolographicIOP`), $\mathsf{Val}(x,r)$ a condition on secrets $x$ and requests to prove $r$ (`ProofRequest`) and $\mathsf b$ a proof bound (`ProofBound`), and fix honest provers (`HolographicIOP.Provers`). The _batch prover_ is a prover with a state (`StatefulProver`) under the keys of $\Pi$ (`HolographicIOP.generateKeys`). An instance $y$ is the disclosed data of a proving step (`DisclosedStep`): $\mathsf{renew}$, or $(p,D)$ with a batch layout $p$ and a list $D$ of pairs $(i,r)$ of a slot and a request. A published value is a publication, and a proof is a step response (`Publication`).

Its secrets are those of $\Pi$, and a witness $u=(r_0,\dots,r_{m-1})$ lists all $m \in \mathbb N$ requests of a batch. Its state is a memory $(\mathsf{st}, \Psi)$, and it starts, as in `HolographicIOP.Provers.start`.
It runs the steps $\mathsf{Ren}$ and $\mathsf{Prv}$ of the honest provers (`HolographicIOP.Provers.State`). Let $O$ be the pair of commit outputs in $\mathsf{st}$.

- At $y=\mathsf{renew}$ it sets $\mathsf{st}\gets\mathsf{Ren}(\mathsf{st})$ and $\Psi\gets\mathsf{Pub}(\Psi,O)$, with the published proof strings $\mathsf{Pub}$ and the new $O$. It responds with the commitment to the safeguard in $O$, $\Psi$ and no slot proofs.
- At $y=(p,D)$ it runs $\mathsf{Prv}$ on $p$, the prover key of $p$, $\mathsf{st}$ and the batch $u$, with each score put before its prompt. This gives a batch string $\pi_{\mathsf{bat}}$, and a slot proof $\sigma_i$ per slot $i$. It responds with the commitment to the safeguard in $O$, $\Psi$, whose batch string is set to $\pi_{\mathsf{bat}}$, and the $\sigma_i$ for $(i,r)\in D$, in order. Its memory stays.

Let $\mathsf{WF}(r)$ say that prompt and output of $r$ are well formed for $\Pi$, and let $\operatorname{score}(r)$ be the score of $r$. The pair $(y,u)$ is admitted for secrets $x$ if $\mathsf b$ admits $y$ after the earlier steps and the following holds. At $y=\mathsf{renew}$, $m=0$. At $y=(p,D)$,
$$\begin{array}{l}
\text{the prompts and outputs of } u \text{ can form a batch at }p,\\
\forall r\in u:\ \big(\mathsf{WF}(r)\Rightarrow\mathsf{Val}(x,r)\big)\wedge\big(\neg\mathsf{WF}(r)\Rightarrow\operatorname{score}(r)=0\big),\\
\forall(i,r)\in D:\ i<m\wedge r_i=r\wedge\mathsf{WF}(r).
\end{array}$$ -/
def HolographicIOP.batchProver (P : HolographicIOP)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : P.Provers) (bound : ProofBound) :
    StatefulProver P.Keys Publication (DisclosedStep P) StepAnswer :=
  let texts (r : ProofRequest) := (r.prompt, r.output)
  let message (r : ProofRequest) := (r.score :: r.prompt, r.output)
  { Secrets := P.Secrets
    Witness := List ProofRequest
    State := H.Memory
    start _ x := H.start x
    prove
      | _, (state, published), .renew, _ => do
        let state ← H.renew state
        let published := publishedStrings (some published) state.outputs
        pure (((state.outputs.safeguard.commitment, published), []),
          state, published)
      | keys, (state, published), .prove p disclosed, requests => do
        let (batch, part) ←
          H.prove p (keys.proverKey p) state (requests.map message)
        let (slots, _) := disclosed.unzip
        pure (((state.outputs.safeguard.commitment, { published with batch }),
          slots.map part), state, published)
    Admits x earlier step requests :=
      let Formed (r : ProofRequest) := P.WellFormed r.prompt r.output
      bound.Admits earlier step ∧ (step = .renew → requests = []) ∧
      ∀ p disclosed, step = .prove p disclosed →
        P.Admitted p (requests.map texts) ∧
        (∀ r ∈ requests, if Formed r then IsValid x r else r.score = 0) ∧
        ∀ i r, (i, r) ∈ disclosed → requests[i]? = some r ∧ Formed r }

/-! **The check of published proof strings.** Take an IOP (`HolographicIOP`), commitments $C$ to weights and $C'$ to a safeguard (`Commitment`), and a proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`). Under the proof-of-work fallback (`decides`), the _check of published proof strings_ draws the random string (`HolographicIOP.drawString`) and decides whether $C$ and $C'$ pass the check of their strings in $\Psi$ (`Encoding.checkCommitment`), each followed by that of its working-copy string (`checkCopy`). -/
def HolographicIOP.checkPublished (P : HolographicIOP) (C C' : Commitment)
    (strings : SharedProof) : DeterministicAlgorithm Bool :=
  decides do
    let string ← P.drawString
    let (own, own') := (strings.weights, strings.safeguard)
    let _ ← checkCopy (← P.weights.checkCommitment string C own) own.copy
    checkCopy (← P.safeguard.checkCommitment string C' own') own'.copy

/-! **Passing disclosed proofs.** Let $\Pi$ be an IOP (`HolographicIOP`), $x = (w, g)$ secrets of $\Pi$, $H$ a hash function, and $K$ keys (`HolographicIOP.generateKeys`) with commit keys $\mathsf{ck}, \mathsf{ck}'$ and a verifier key $\mathsf{vk}_p$ for each batch layout $p$. Let $\mathsf{pub}$ be a publication (`Publication`) with commitments $C$ to weights and $C'$ to the safeguard, and $L$ a list of pairs of disclosed data (`DisclosedStep`) and step response. _The disclosed proofs pass_, written $\mathsf{Pass}^H_\Pi(x, K, \mathsf{pub}, L)$, if the following holds.

Let $\mathsf{Com}^H(w; \theta)$ and $\mathsf{Com}'^H(g; \theta')$ be the commitments to $w$ and to $g$ with randomness $\theta$ and $\theta'$ (`HolographicIOP.commit`). Then $C = \mathsf{Com}^H(w; \theta)$ for some $\theta$, and $C' = \mathsf{Com}'^H(g; \theta')$ for some $\theta'$.
Take a pair in $L$ with disclosed data $y$, a commitment $D'$, a proof-string tuple $\Psi$ and $m \in \mathbb N$ slot proofs $\sigma_j$ with slot strings $c_j$, for $1 \le j \le m$.

- The strings of the two commitments in $\Psi$ have the keys $\mathsf{ck}$ and $\mathsf{ck}'$.
- If $y = \mathsf{renew}$, both strings have a link proof, and $\Psi$ passes its check under $C, C'$ and $H$ (`HolographicIOP.checkPublished`).
- If $y$ has the batch layout $p$ and $l \in \mathbb N$ requests $r_j$ at slots $i_j$, for $1 \le j \le l$, then $D' = C'$, $m = l$ and the display below holds.

Write $\mathsf{slot}$ for the slot number (`slotNumber`) and $\mathsf{Check}$ for the decision ($1$ for yes) of the full request check (`HolographicIOP.checkAll`, `Check.Passes`).
$$\forall j :\ \mathsf{slot}(c_j) = i_j \ \wedge\ \mathsf{Check}^H\big(C, C', r_j, (p, \mathsf{vk}_p, \Psi), \sigma_j\big) = 1$$ -/
def HolographicIOP.DisclosedPass (P : HolographicIOP)
    (secrets : P.Secrets) (hash : Hash) (keys : P.Keys)
    (published : Publication)
    (steps : List (DisclosedStep P × StepAnswer)) : Prop :=
  let ((C, C'), _) := published
  ((∃ ρ, C = (P.commit P.weights secrets.weights ρ).evaluate hash) ∧
    ∃ ρ, C' = (P.commit P.safeguard secrets.safeguard ρ).evaluate hash) ∧
  ∀ step D' strings parts, (step, (D', strings), parts) ∈ steps →
    (strings.weights.key = keys.modelKey ∧
      strings.safeguard.key = keys.constraintsKey) ∧
    match step with
    | .renew => strings.weights.link.isSome ∧ strings.safeguard.link.isSome ∧
        (P.checkPublished C C' strings).evaluate hash = true
    | .prove p disclosed => D' = C' ∧ disclosed.length = parts.length ∧
      ∀ slot r part, ((slot, r), part) ∈ disclosed.zip parts →
        (let (slotString, _) := part; slotNumber slotString = slot) ∧
        (P.checkAll C C' r ⟨p, keys.verifierKey p, strings⟩ part).Passes hash

end Statements.Surface
