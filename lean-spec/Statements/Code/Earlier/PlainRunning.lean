-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.JudgePrograms
import Statements.Operating
import Statements.Code.Earlier.Published
import Statements.ShowingLater
import Statements.Testing
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Indistinguishable provers.** Take an indexer, two provers with a state (`StatefulProver`) and a number $N$ of proofs. The provers are _indistinguishable_ with error $\delta$ if the following holds.
Let an adversary be given the keys, make at most $n$ hash queries, and return a pair of sessions (`StatefulProver.Session`) as follows.

- There is one session with each prover, within $n'$ queries and $\min(k, N)$ proofs.
- The sessions have the same verifier and the same number of proofs.
- At each view, their environments pick the same instance, or both pick none.
There is one experiment for each prover, in which the indexer and the adversary run (`afterIndexer`), and then the session with this prover (`StatefulProver.Session.real`). Its result consists of the keys, the verifier and the view, or is empty if the indexer refuses. The statistical distance (`statisticalDistance`) between the two results is at most $\delta(n + n', k)$. -/
def StatefulProver.IndistinguishableFrom {Keys Published Instance Proof : Type}
    (Z Z' : StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm (Option Keys))
    (N : ℕ) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (adversary : Keys → Bounded n
      {x : Z.Session n' (min k N) × Z'.Session n' (min k N) //
        let (S, S') := x
        S.verifier = S'.verifier ∧ S.proofs = S'.proofs ∧
          ∀ view, S.nextInstance view = S'.nextInstance view}),
    let first := do
      let some (keys, ⟨(S, _), _⟩) ← afterIndexer index adversary | pure none
      pure (some (keys, S.verifier, ← S.real keys))
    let second := do
      let some (keys, ⟨(_, S'), _⟩) ← afterIndexer index adversary | pure none
      pure (some (keys, S'.verifier, ← S'.real keys))
    statisticalDistance (Prob first) (Prob second) ≤ δ (n + n') k

/-! **Published protocols with several model blocks.** These are published protocols whose model classes have several model blocks (`KL.Dsl.Spec`). -/
def Published.withSeveralBlocks : List Published :=
  [.hidden, .hidden8K, .hidden128K]

/-! **Correctly scored requests to prove.** Take secrets of a protocol, with the model behavior $R$ of their model (`KL.Eval.eval`) and their constraint set $B$. A request to prove is _correctly scored_ if it is the encoding (`encode`) of a request with the following properties.

- It is well formed (`KL.Eval.Request.WellFormed`) for $R$ and the start token and added tokens of $B$.
- Its score is met for each decoding rule of $B$ (`KL.Eval.Scored.IsMet`). If there is none, both score levels are `any` and the end bit is $0$.
- Its safeguard bits are the revealed ones (`KL.Eval.ConstraintSet.revealed`). -/
def ExplicitProtocol.IsCorrectlyScored {claim} (P : ExplicitProtocol claim)
    (x : P.iop.Secrets) (r : ProofRequest) : Prop :=
  let R := KL.Eval.eval claim.spec (P.model x.weights)
  let B := P.constraints x.safeguard
  ∃ y : Request, encode claim.spec y = r ∧
    y.WellFormed R B.start_token B.addedTokens ∧
    (∀ name D, (name, .scored D) ∈ B.items → D.IsMet R y.toRequest) ∧
    ((∀ name D, (name, .scored D) ∉ B.items) →
      y.score = { sum_level := none, outlier_level := none
                  end_bit := false }) ∧
    y.bits = B.revealed R y.toRequest

/-! **The bound-enforcing batch prover.** The data of a batch prover (`HolographicProtocol.batchProver`) and a number $t$ give the following prover with a state, the _bound-enforcing batch prover_ for $t$ proving steps. Its instances are instructions (`BatchInstruction`), and there is no further witness. Let $Z$ be the batch prover for these data, but with one link proof and one batch in place of the chosen proof bound. The secrets of the bound-enforcing batch prover are secrets of $Z$ with a list of requests for each batch number. It starts as $Z$ does, and keeps a _step log_ with one entry for each proving step so far.
A proving step is _refused_ unless the chosen proof bound admits it after the earlier ones that weren't refused (`ChosenProofBound.Admits`). In this case the step log gets a refusal, and the prover returns nothing. Otherwise the following happens.

1. The batch prover $Z$ responds to the proving step. For a batch step, it proves the requests of the batch number, and its step response covers all slots (`StepAnswer`).
2. The step log gets the batch layout, if any, the proof-string tuple, and the client string and the opening of each slot.
3. The prover returns the proof-string tuple and the three salted commitments of each slot (`HolographicProtocol.proveBatch`). Two are read off the opening, and the third is computed from it as in the check (`HolographicProtocol.readOpening`), under the proof-of-work fallback (`withWorkFallback`).
A disclosure instruction is answered from the step log, with the proof-string tuple of its proving step, and the client string and the opening of its slot. The prover returns nothing if the step log has a refusal or no entry for this proving step. The request and the batch layout of the instruction aren't read.
- A proving step is admitted if fewer than $t$ came before, refused ones included, and $Z$ admits it as a first proving step that discloses no request. Here a batch step has the requests of its batch number.
- A disclosure instruction is admitted if it refers to an earlier batch step with the same batch layout, refused or not, and $Z$ admits this batch step, with the requests of its batch number, as a first proving step that discloses the request at the slot. -/
def HolographicProtocol.boundEnforcingProver (P : HolographicProtocol)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : HonestProvers P) (bound : ChosenProofBound)
    (secrets : Set P.Secrets) (t : ℕ) :
    StatefulProver P.Keys Publication
      (BatchInstruction P) (Option (StepAnswer × Bytes)) :=
  let Z := P.batchProver IsValid H ⟨1, 1⟩ secrets
  { Secrets := secrets × (ℕ → List ProofRequest)
    Witness := Unit
    State := (ℕ → List ProofRequest) × H.Memory ×
      List (Option (Option P.BatchLayout × StepAnswer))
    start := fun keys (x, named) => do
      let (published, memory) ← Z.start keys x
      pure (published, named, memory, [])
    prove := fun keys (named, memory, log) instruction _ =>
      match instruction with
      | .inl step =>
        let layout := step.map fun (p, _) => p
        if bound.Admits (log.reduceOption.map fun (done, _) => done) layout
        then do
          let all p := (List.range (P.maxBatchSize p)).map
            (·, (⟨[], [], 0, 0⟩ : ProofRequest))    -- only slots are read
          let ((strings, own), memory) ← Z.prove keys memory
            (layout.map fun p => (p, all p))
            (step.elim [] fun (_, name) => named name :)
          let salted ← withWorkFallback <| own.mapM fun (_, opening) => do
            pure ((opening.drop 4).take 64 ++ (← hash (tagged 24
              ((opening.drop 68).take (32 + layout.elim 0 P.maskLength)))))
          pure (some ((strings, []), salted.flatten),
            named, memory, log ++ [some (layout, strings, own)])
        else pure (none, named, memory, log ++ [none])
      | .inr (n, _, slot, _) =>
        let logged := log[n]?.join.map fun (_, strings, own) =>
          ((strings, own[slot]?.toList), [])
        pure (logged, named, memory, log)
    Admits := fun (x, named) earlier instruction _ =>
      let steps := earlier.filterMap Sum.getLeft?
      match instruction with
      | .inl step => steps.length < t ∧
        Z.Admits x [] (step.map fun (p, _) => (p, []))
          (step.elim [] fun (_, name) => named name :)
      | .inr (n, p, slot, r) => ∃ name, steps[n]? = some (some (p, name)) ∧
        Z.Admits x [] (some (p, [(slot, r)])) (named name) }

/-! **The staggered batch prover.** The data of a joint batch prover (`jointProver`) give the following prover with a state (`StatefulProver`), the _staggered batch prover_.

- An instance is either a _start step_, which is the number of a batch prover, or a proving step with such a number, as for the joint batch prover.
- A witness is a list of requests.
- A proof consists of the publication of this batch prover (`Publication`) and a step response (`StepAnswer`).

At its own start, it draws the shared randomness and publishes nothing. It starts a batch prover when an instance first names it, with the shared randomness (`HonestProvers.startBatchProver`), and keeps the result.
The step response to a start step has the published proof strings and no pairs. A proving step is answered by its batch prover (`HolographicProtocol.batchProver`) as in the joint batch prover, from the memory after its last step.
A start step is always admitted. A proving step has to be admitted by the joint batch prover, after the earlier proving steps. -/
def staggeredProver {n : ℕ} (P : Fin n → HolographicProtocol)
    (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop)
    (bound : Fin n → ChosenProofBound) (J : JointProvers P)
    (secrets : Set (∀ i, (P i).Secrets)) :
    StatefulProver (∀ i, (P i).Keys) Unit
      (Fin n ⊕ Σ i, DisclosedStep (P i)) (Publication × StepAnswer) :=
  let Z i := (P i).batchProver (IsValid i) (J.provers i) (bound i) .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := (∀ i, (P i).Secrets) × J.Shared ×
      (∀ i, Option (Publication × (J.provers i).Memory)) ×
      (∀ i, Option (J.provers i).Memory)
    start _ x := do pure ((), x, ← J.draw, fun _ => none, fun _ => none)
    prove := fun keys (x, shared, first, latest) step requests =>
      let started i := (first i).elim
        ((J.provers i).startBatchProver (x i) (J.use shared i)) pure
      match step with
      | .inl i => do
        let made ← started i
        let (published, _) := made
        pure ((published, published.strings, []),
          x, shared, Function.update first i made, latest)
      | .inr ⟨i, step⟩ => do
        let made ← started i
        let (published, initial) := made
        let (answer, memory) ←
          (Z i).prove (keys i) ((latest i).getD initial) step requests
        pure ((published, answer), x, shared, Function.update first i made,
          Function.update latest i (some memory))
    Admits x earlier step requests := ∀ own ∈ step.getRight?,
      (jointProver P IsValid bound J secrets).Admits x
        (earlier.filterMap (·.getRight?)) own requests }

end Statements
