-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Batches
import Statements.Surface.BatchErrors
import Statements.Surface.Running
import Statements.Surface.Slots

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Disclosure of further requests.** A batch step $(p, D)$ with batch layout $p$ and list $D$ of disclosed requests (`DisclosedStep`) is extended by a list $D'$ of further requests with their slots to the step with the concatenated list, $(p, D' \,\|\, D)$. A renewal step is unchanged. -/
def DisclosedStep.disclosing {P} :
    DisclosedStep P → (more : List (ℕ × ProofRequest)) → DisclosedStep P
  | .renew, _ => .renew
  | .prove p disclosed, more => .prove p (more ++ disclosed)

/-! **Passing proving steps with opened slots.** Take an IOP (`HolographicIOP`), secrets, a hash function $H$, keys (`HolographicIOP.generateKeys`) and a publication (`Publication`) with commitments $C, C'$. The proving steps of a list (`DisclosedStep`), each with opened slots, a step response and openings (`StatefulProver.openingSlots`), _pass_ if both of the following hold.

Without the opened slots and their openings, the disclosed proofs pass (`HolographicIOP.DisclosedPass`).
Take a batch step in the list, at a batch layout $p$, with proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`) and $q \in \mathbb N$ opened slots $i_j$ with safeguard bits $\beta_j$, for $1 \le j \le q$. It has $q$ openings $o_j$, and each $(i_j, \beta_j, o_j)$ passes the check without prompt and output (`HolographicIOP.checkWithoutMessages`) at $H$ (`Check.Passes`), for $C, C'$ and the proof of $p$, its verifier key and $\Psi$. -/
def HolographicIOP.OpenedPass (P : HolographicIOP)
    (secrets : P.Secrets) (hash : Hash) (keys : P.Keys)
    (published : Publication)
    (steps : List ((DisclosedStep P × List (ℕ × ℕ)) ×
      StepAnswer × List Bytes)) : Prop :=
  P.DisclosedPass secrets hash keys published
    (steps.map (Prod.map Prod.fst Prod.fst)) ∧
  let ((C, C'), _) := published
  ∀ p disclosed opened D' strings parts openings,
    ((.prove p disclosed, opened), ((D', strings), parts), openings) ∈ steps →
    opened.length = openings.length ∧
    ∀ slot bits opening, ((slot, bits), opening) ∈ opened.zip openings →
      (P.checkWithoutMessages C C' ⟨slot, bits, opening⟩
        ⟨p, keys.verifierKey p, strings⟩).Passes hash

/-! **Instructions to a bound-enforcing batch prover.** For an IOP (`HolographicIOP`), an _instruction_ is one of the following.

- A proving step: the renewal step $\mathsf{renew}$, or a batch step $(p, h)$ with a batch layout $p$ and a _batch number_ $h \in \mathbb{N}$.
- A _disclosure instruction_ $(i, p, j, r)$ with the position $i \in \mathbb{N}$ of a proving step, counted from $0$, a batch layout $p$, a slot $j \in \mathbb{N}$ and a request to prove $r$ (`ProofRequest`). It discloses $r$ at slot $j$. -/
abbrev BatchInstruction (P : HolographicIOP) : Type :=
  Option (P.BatchLayout × ℕ) ⊕ ℕ × P.BatchLayout × ℕ × ProofRequest

/-! **Correctly scored requests to prove.** Let $P$ be a protocol (`ExplicitProtocol`) with model class $s$. For secrets $(w, g)$, weights and a safeguard, let $R$ be the model behavior under $s$ of the model of $w$ (`KL.Eval.eval`), $B$ the constraint set of $g$ and $\mathsf{Dec}_B$ the set of its decoding rules (`KL.Eval.Scored`). Let $\mathsf{enc}_s$ be the encoding of requests (`encode`). A request to prove $r$ (`ProofRequest`) is _correctly scored_ if $r = \mathsf{enc}_s(\hat r)$ for a request with safeguard bits $\hat r$ (`Request`) that has the following properties.

- It is well formed (`KL.Eval.Request.WellFormed`) for $R$ and the start token and added tokens of $B$.
- Its score is met at $R$ for all $D \in \mathsf{Dec}_B$ (`KL.Eval.Scored.IsMet`). If $\mathsf{Dec}_B = \emptyset$, both score levels are `any` and the end bit is $0$.
- Its safeguard bits are the revealed ones for $B$ and $R$ (`KL.Eval.ConstraintSet.revealed`). -/
def ExplicitProtocol.IsCorrectlyScored (P : ExplicitProtocol)
    (x : P.iop.Secrets) (r : ProofRequest) : Prop :=
  let R := KL.Eval.eval P.spec (P.model x.weights)
  let B := P.constraints x.safeguard
  ∃ y : Request, encode P.spec y = r ∧
    y.WellFormed R B.start_token B.addedTokens ∧
    (∀ name D, (name, .scored D) ∈ B.items → D.IsMet R y.toRequest) ∧
    ((∀ name D, (name, .scored D) ∉ B.items) →
      y.score = { sum_level := none, outlier_level := none
                  end_bit := false }) ∧
    y.bits = B.revealed R y.toRequest

/-! **The bound-enforcing batch prover.** The data of a batch prover (`HolographicIOP.batchProver`), with proof bound $\mathsf b$, and $N \in \mathbb{N}$ give the _bound-enforcing batch prover_ for $N$ proving steps. Its instances are instructions (`BatchInstruction`): proving steps $\mathsf{renew}$ and $(p, h)$, with a batch layout $p$ and a batch number $h$, and disclosure instructions $(i, p, j, r)$ with a position $i$, a slot $j$ and a request $r$. There is no further witness. Let $Z$ be the batch prover for these data with $(1, 1)$ in place of $\mathsf b$, $\mathsf{Adm}_Z$ its admission predicate (`StatefulProver`), and $()$ the empty list.
The secrets are pairs $(x, u)$ of secrets $x$ of $Z$ and a family $u$ with a list $u_h$ of requests for each batch number $h$. It starts as $Z$ does on $x$, and keeps a _step log_ $\Lambda = (\Lambda_0, \Lambda_1, \dots)$, empty at the start.
A proving step is _refused_ unless $\mathsf b$ admits it after the steps at positions $i$ with $\Lambda_i \ne \bot$ (`ProofBound`). At a refused step, $\bot$ is appended to $\Lambda$ and returned. Otherwise the following happens.

1. $Z$ gives a step response (`Publication`). It has a commitment $C'$, a proof-string tuple $\Psi$ and slot proofs $(c_j, o_j)$, each a slot string and an opening. At $\mathsf{renew}$ the witness is empty, and there are no slot proofs. At $(p, h)$ the witness is $u_h$, and $j$ ranges over all slots of $p$.
2. The batch layout, if any, and the step response are appended to $\Lambda$.
3. The prover returns $C'$, $\Psi$, no slot proofs, and the three salted commitments of each slot $j$ (`HolographicIOP.proveBatch`). Two are read off $o_j$, and the third is computed from it as in the check (`HolographicIOP.readOpening`), under the proof-of-work fallback (`withWorkFallback`).
At $(i, p, j, r)$ the prover returns $C'$, $\Psi$ and $(c_j, o_j)$ from $\Lambda_i$, or $C'$ and $\Psi$ alone if there is no slot proof $j$. It returns $\bot$ if $\Lambda_i = \bot$ or $i \ge |\Lambda|$. It reads neither $p$ nor $r$.
Let $y_0, \dots, y_{m-1}$ be the $m$ earlier proving steps, refused ones included. At $(x, u)$ the prover admits
$$\begin{array}{ll}
\mathsf{renew} & \text{iff } m < N \wedge \mathsf{Adm}_Z(x, (), \mathsf{renew}, ()), \\
(p, h) & \text{iff } m < N \wedge \mathsf{Adm}_Z(x, (), (p, ()), u_h), \\
(i, p, j, r) & \text{iff } i < m \wedge \exists h :\ y_i = (p, h) \\
& \quad \wedge\ \mathsf{Adm}_Z(x, (), (p, ((j, r))), u_h).
\end{array}$$ -/
def HolographicIOP.boundEnforcingProver (P : HolographicIOP)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : P.Provers) (bound : ProofBound) (steps : ℕ) :
    StatefulProver P.Keys Publication
      (BatchInstruction P) (Option (StepAnswer × Bytes)) :=
  let Z := P.batchProver IsValid H ⟨1, 1⟩
  let batchOf (named : ℕ → List ProofRequest) :
      Option (P.BatchLayout × ℕ) → List ProofRequest
    | some (_, number) => named number
    | none => []
  let undisclosed : P.BatchLayout × ℕ → P.BatchLayout × List (ℕ × ProofRequest)
    | (p, _) => (p, [])
  { Secrets := P.Secrets × (ℕ → List ProofRequest)
    Witness := Unit
    State := (ℕ → List ProofRequest) × H.Memory ×
      List (Option (Option P.BatchLayout × StepAnswer))
    start
      | keys, (x, named) => do
        let (published, memory) ← Z.start keys x
        pure (published, named, memory, [])
    prove
      | keys, (named, memory, log), .inl step, _ =>
        let layout := step.map Prod.fst
        if bound.Admits (log.reduceOption.map Prod.fst) layout then do
          let unread : ProofRequest := ⟨[], [], 0, 0⟩  -- only slots are read
          let withAllSlots p :=
            (p, (List.range (P.maxBatchSize p)).map (·, unread))
          let ((strings, parts), memory) ← Z.prove keys memory
            (layout.map withAllSlots) (batchOf named step)
          let envelopes : SlotProof → DeterministicAlgorithm Bytes
            | (_, opening) => do
              pure ((opening.drop 4).take 64 ++ (← hash (tagged 24
                ((opening.drop 68).take (32 + layout.elim 0 P.maskLength)))))
          let salted ← withWorkFallback (parts.mapM envelopes)
          pure (some ((strings, []), salted.flatten),
            named, memory, log ++ [some (layout, strings, parts)])
        else pure (none, named, memory, log ++ [none])
      | _, (named, memory, log), .inr (i, _, slot, _), _ =>
        match log[i]?.join with
        | some (_, strings, parts) =>
          pure (some ((strings, parts[slot]?.toList), []), named, memory, log)
        | none => pure (none, named, memory, log)
    Admits
      | (x, named), earlier, instruction, _ =>
        let done := earlier.filterMap Sum.getLeft?
        match instruction with
        | .inl step => done.length < steps ∧
          Z.Admits x [] (step.map undisclosed)
            (batchOf named step)
        | .inr (i, p, slot, r) =>
          ∃ number, done[i]? = some (some (p, number)) ∧
            Z.Admits x [] (.prove p [(slot, r)]) (named number) }

/-! **Passing instructions.** Take an IOP $\Pi$ (`HolographicIOP`), a proof bound $\mathsf b$ (`ProofBound`), secrets $x$ and keys $K$ of $\Pi$ (`HolographicIOP.generateKeys`), a hash function $H$ and a publication $\mathsf{pub}$ (`Publication`). Let $L$ be a list of pairs $(y, a)$ of an instruction $y$ (`BatchInstruction`) and a response $a$, which is $\bot$ or a step response with a byte string for salted commitments (`HolographicIOP.boundEnforcingProver`). An instruction is a proving step, $\mathsf{renew}$ or $(p, h)$ with a batch layout $p$ and a batch number $h$, or it is $(i, p, j, r)$ with a position $i$, a slot $j$ and a request $r$. Let $\gamma(a)$ be the pair of the commitment and the proof-string tuple of $a$, with $\gamma(\bot) = \bot$, and let $(y_i, a_i)_{i < m}$ be the $m$ pairs of $L$ with a proving step (`leftEntries`). The instructions of $L$ _pass_ if the following holds.

For all $i < m$,
$$a_i \ne \bot \iff \mathsf b \text{ admits } y_i \text{ after } (y_e)_{e < i,\ a_e \ne \bot}.$$
For all $((i, p, j, r), a) \in L$, we have $i < m$ and $\gamma(a) = \gamma(a_i)$.
Let $L'$ list the pairs $(y', a')$ for $(y, a) \in L$ with $a \ne \bot$, where $a'$ is the step response in $a$ and, with the empty list $()$, $y'$ is given by
$$\begin{gathered} \mathsf{renew}' = \mathsf{renew}, \quad (p, h)' = (p, ()), \\ (i, p, j, r)' = (p, ((j, r))). \end{gathered}$$
Let $\Pi'$ be $\Pi$, changed so that each batch layout allows all prompts. Then the disclosed proofs in $L'$ pass for $\Pi'$, $x$, $H$, $K$ and $\mathsf{pub}$ (`HolographicIOP.DisclosedPass`). -/
def HolographicIOP.InstructionsPass (P : HolographicIOP)
    (bound : ProofBound) (secrets : P.Secrets) (hash : Hash)
    (keys : P.Keys) (published : Publication)
    (instructions : List (BatchInstruction P × Option (StepAnswer × Bytes))) :
    Prop :=
  let steps := leftEntries instructions
  let stringsOf : StepAnswer × Bytes → Commitment × SharedProof
    | ((strings, _), _) => strings
  (let answered : Option (P.BatchLayout × ℕ) × Option (StepAnswer × Bytes) →
      Bool
    | (_, answer) => answer.isSome
  ∀ i step answer, steps[i]? = some (step, answer) →
    (answer.isSome ↔ bound.Admits
      (((steps.take i).filter answered).map Prod.fst) step)) ∧
  (∀ i disclosed answer, (.inr (i, disclosed), answer) ∈ instructions →
    ∃ step earlier, steps[i]? = some (step, earlier) ∧
      earlier.map stringsOf = answer.map stringsOf) ∧
  let asStep : BatchInstruction P × Option (StepAnswer × Bytes) →
      Option (DisclosedStep P × StepAnswer)
    | (_, none) => none
    | (.inl none, some (a, _)) => some (.renew, a)
    | (.inl (some (p, _)), some (a, _)) => some (.prove p [], a)
    | (.inr (_, p, slot, r), some (a, _)) => some (.prove p [(slot, r)], a)
  { P with Allows _ _ := True }.DisclosedPass secrets hash keys published
    (instructions.filterMap asStep)

/-! **The slot-opening prover.** Let $Z$ be a bound-enforcing batch prover (`HolographicIOP.boundEnforcingProver`) for an IOP (`HolographicIOP`). Let a map $b'$ give a number $b'(p', x, \vec m, j') \in \mathbb N$, the _slot bits_, for a batch layout $p'$, secrets $x$ of the IOP, a list $\vec m$ of prompts with scores and outputs, and a slot $j'$. The following prover, with the secrets and start of $Z$, is the _slot-opening prover_ of $Z$ and $b'$, which opens slots later. An instance is an instruction (`BatchInstruction`) or an _opened slot_ $(i, p, j, \beta)$: the position $i$ of a proving step, a batch layout $p$, a slot $j$ and safeguard bits $\beta$.
$Z$ answers instructions. Let $r_\beta$ be the request to prove (`ProofRequest`) with empty prompt and output, score $0$ and safeguard bits $\beta$. Then $(i, p, j, \beta)$ gets the response of $Z$ to the disclosure instruction $(i, p, j, r_\beta)$, with empty slot strings.
An instruction is admitted if $Z$ admits it after the earlier instructions. $(i, p, j, \beta)$ is admitted if the following conditions hold.

- The earlier proving step $i$ is a batch step $(p, h)$ with batch number $h$, which $Z$ admits as a first instruction.
- $j$ is a slot of $p$.
- $\beta = b'(p, x, \vec m, j)$, where the secrets of $Z$ have the secrets $x$ of the IOP and the requests of $h$, and $\vec m$ lists their prompts, with the score in front, and outputs. -/
def HolographicIOP.slotOpeningProver (P : HolographicIOP)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (bitsAt : P.BatchLayout → P.Secrets →
      List (List Token × List Token) → (slot : ℕ) → ℕ)
    (H : P.Provers) (bound : ProofBound) (steps : ℕ) :
    StatefulProver P.Keys Publication
      (BatchInstruction P ⊕ ℕ × P.BatchLayout × ℕ × ℕ)
      (Option (StepAnswer × Bytes)) :=
  let Z := P.boundEnforcingProver IsValid H bound steps
  let message (r : ProofRequest) := (r.score :: r.prompt, r.output)
  { Z with
    prove
      | keys, state, .inl instruction, u => Z.prove keys state instruction u
      | keys, state, .inr (i, p, slot, bits), u => do
        let (answer, state) ←
          Z.prove keys state (.inr (i, p, slot, ⟨[], [], 0, bits⟩)) u
        let openingOnly : SlotProof → SlotProof
          | (_, opening) => ([], opening)
        let withoutSlotString : StepAnswer × Bytes → StepAnswer × Bytes
          | ((strings, parts), rest) =>
            ((strings, parts.map openingOnly), rest)
        pure (answer.map withoutSlotString, state)
    Admits
      | (x, named), earlier, y, u =>
        let instructions := earlier.filterMap Sum.getLeft?
        match y with
        | .inl instruction => Z.Admits (x, named) instructions instruction u
        | .inr (i, p, slot, bits) => ∃ number,
          (instructions.filterMap Sum.getLeft?)[i]? =
            some (some (p, number)) ∧
          Z.Admits (x, named) [] (.inl (some (p, number))) u ∧
          slot < P.maxBatchSize p ∧
          bits = bitsAt p x ((named number).map message) slot }

end Statements.Surface
