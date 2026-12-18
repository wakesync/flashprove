-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.SlotsLater
import Statements.Code.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Same-weights protocols that run together.** Take up to $16$ published same-weights protocols, not necessarily distinct (`PublishedSameWeights`). Each served protocol has a chosen proof bound (`ChosenProofBound`) and a number for each of its two commitments. Let $N$ be the number of working copies, counting one for each protocol and each chosen link proof. They _run together_ if they have one reference number, each proof bound (`ProtocolClaim`) has at least three batches more than chosen and at least $N - 1$ link proofs, and protocols with the same number are meant for one commitment. -/
def PublishedSameWeights.RunTogether {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) : Prop :=
  let claim i := (name i).claim.served.claim
  last < 16 ∧
  (∀ i, (name i).claim.reference = (name 0).claim.reference ∧
    (chosen i).batches + 3 ≤ (claim i).bound.batches ∧
    ∑ j, ((chosen j).links + 1) ≤ (claim i).bound.links + 1) ∧
  ∀ i j, let (c, c') := ((claim i).commitments, (claim j).commitments)
    ((number i).weights = (number j).weights → c.weights = c'.weights) ∧
    ((number i).safeguard = (number j).safeguard → c.safeguard = c'.safeguard)

/-! **Linked provers.** Take several IOPs, each with the IOP of a same-weights protocol (`ExplicitSameWeights`). _Linked provers_ are joint provers (`JointProvers`) with the following.

- An algorithm that is given reference weights of the first same-weights IOP, and draws an encoding prover (`Committer`) and a random tape.
- For each same-weights IOP, a batch layout and an algorithm that draws an online prover (`OnlineProver`). It is given the memory of the batch prover (`HonestProvers.Memory`), the reference weights and their random tape.
- For each IOP, a provability condition (`HolographicProtocol.Provability`). -/
structure LinkedProvers {n : ℕ} (P T : Fin (n + 1) → HolographicProtocol)
    extends JointProvers P where
  Tape : Type
  committer : (T 0).Safeguard →
    RandomizedAlgorithm (Committer (T 0).safeguard × Tape)
  onlineProver : ∀ i, (provers i).Memory → (T 0).Safeguard → Tape →
    RandomizedAlgorithm OnlineProver
  batchLayout : ∀ i, (T i).BatchLayout
  Provable : ∀ i, (P i).Provability

/-! **Specified linked provers.** For each set of secrets there is a set of linked provers (`LinkedProvers`), the _specified linked provers_. -/
structure SpecifiedLinkedProvers {n : ℕ}
    (P T : Fin (n + 1) → HolographicProtocol) where
  on : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)

/-! **The linked batch prover.** The _linked batch prover_ is a staggered batch prover $Z$ (`staggeredProver`) of linked provers (`LinkedProvers`), whose secrets also have reference weights. An instance is one of $Z$, which $Z$ admits and answers, or a _same-weights step_, which is the number of a batch prover and is admitted once. A batch step is admitted only if its list of requests is provable.

At a same-weights step, the batch prover is started as in $Z$. At the first such step, the commit output of the reference weights is computed (`Encoding.commitOutput`) and kept. A map may be given that is applied to this algorithm.
The empty request (`emptyRequest`) is proved as a batch (`HolographicProtocol.proveBatch`) with the empty committed index, on the first commit output for the batch prover's weights and the one for the reference weights. The step response has the published proof strings of both, the batch string, and the client string and the opening for slot $0$. -/
def linkedProver {n : ℕ} (P T : Fin (n + 1) → HolographicProtocol)
    (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop)
    (bound : Fin (n + 1) → ChosenProofBound) (H : LinkedProvers P T)
    (secrets : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard))
    (run : RandomizedAlgorithm (CommitOutput × H.Tape) →
      RandomizedAlgorithm (CommitOutput × H.Tape) := fun A => A) :
    StatefulProver (∀ i, (P i).Keys) Unit
      ((Fin (n + 1) ⊕ Σ i, DisclosedStep (P i)) ⊕ Fin (n + 1))
      (Publication × StepAnswer) :=
  let Z := staggeredProver P IsValid bound H.toJointProvers .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := Z.State × (T 0).Safeguard × Option (CommitOutput × H.Tape)
    start := fun keys ⟨(x, m), _⟩ => do
      let (_, state) ← Z.start keys ⟨x, trivial⟩
      pure ((), state, m, none)
    Admits := fun ⟨(x, _), _⟩ earlier => fun
      | .inl step => fun requests =>
        Z.Admits ⟨x, trivial⟩ (earlier.filterMap (·.getLeft?)) step requests ∧
        ∀ i p shown, step = .inr ⟨i, some (p, shown)⟩ →
          H.Provable i (x i) p requests
      | step => fun _ => step ∉ earlier
    prove := fun keys (state, m, reference) step requests =>
      match step, state with
      | .inl step, _ => do
        let (answer, state) ← Z.prove keys state step requests
        pure (answer, state, m, reference)
      | .inr i, (x, shared, first, latest) => do
        let made ← (first i).elim
          ((H.provers i).startBatchProver (x i) (H.use shared i)) pure
        let reference ← reference.elim (run do
          let (committer, ρ) ← H.committer m
          let salts ← drawSalts 32
          pure (← withWorkFallback ((T 0).safeguard.commitOutput
            (ofSafeguard := true) (linking := false)
            [] m committer salts salts), ρ)) pure
        let ((published, initial), output, ρ) := (made, reference)
        let (_, _, _, own, _) := initial
        let outputs := (own.weights, output)
        let online ← H.onlineProver i initial m ρ
        let r := emptyRequest
        let (batch, readers) ← withWorkFallback ((T i).proveBatch
          (H.batchLayout i) {} outputs [(r.score :: r.prompt, r.output)]
          online (← drawSalts 40))
        pure ((published,
            { publishedStrings none outputs with batch }, [readers 0]),
          (x, shared, Function.update first i made, latest), m, reference) }

end Statements
