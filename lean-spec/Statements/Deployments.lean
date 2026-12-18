-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Equality
import Statements.JudgeRelation
import Statements.PartialProving
import Statements.Shared
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Sharing maps.** A _sharing map_ says which commitments and reference weights the batch provers of a provider have in common. It gives the numbers of batch provers, judge models, commitments, reference weight sets and same-weights proofs, and the following maps.

- Each batch prover is assigned one commitment for its weights and one for its safeguard. Two batch provers _share_ weights, or a safeguard, if they are assigned the same commitment for it.
- Each same-weights proof is assigned a batch prover and a reference weight set.
- Each reference weight set is assigned a same-weights proof, its _committing proof_. -/
structure SharingMap where
  (batchProvers judges commitments references comparisons : ℕ)
  commitmentOf : Fin batchProvers → (ofSafeguard : Bool) → Fin commitments
  batchProverOf : Fin comparisons → Fin batchProvers
  referenceOf : Fin comparisons → Fin references
  committing : Fin references → Fin comparisons

/-! **Proving components.** A _proving component_ consists of a keyed IOP (`KeyedIOP`), a condition that says which requests are valid, a chosen proof bound (`ChosenProofBound`), and restriction marks, which say which length variants are restricted (`ExtendedProvers`). -/
structure ProvingComponent where
  {D : Type}
  translated : KeyedIOP D
  IsValid : Tensors → Tensors → ProofRequest → Prop
  bound : ChosenProofBound
  isRestricted : (variant : ℕ) → Bool

/-! **Keyed systems.** A _keyed system_ consists of a sharing map (`SharingMap`), a proving component for each batch prover and each judge model (`ProvingComponent`), and an IOP for each same-weights proof. -/
structure KeyedSystem extends SharingMap where
  component : Fin batchProvers ⊕ Fin judges → ProvingComponent
  comparison : Fin comparisons → HolographicProtocol

/-! **The IOP of a proving component.** This is the IOP in its keyed IOP. -/
abbrev KeyedSystem.iop (z : KeyedSystem) (i) :=
  (z.component i).translated.iop

/-! **The secrets of a keyed system.** _Secrets_ for a keyed system consist of the following.

- For each proving component, both secrets of its IOP.
- For each reference weight set, a secret that determines its tensors. This secret takes the place of the safeguard in the IOP of the committing proof (`SharingMap`). -/
structure KeyedSystem.Secrets (z : KeyedSystem) where
  own : ∀ i, (z.iop i).Secrets
  reference : ∀ j, (z.comparison (z.committing j)).Safeguard

/-! **The provers of a keyed system.** _Provers_ $H$ for a keyed system (`KeyedSystem`) consist of the following.

Honest provers for the IOP of each proving component (`HonestProvers`), with shared randomness as for joint provers (`JointProvers`).
- For each reference weight set, an algorithm that is given its secret (`KeyedSystem.Secrets`) and draws an encoding prover (`Committer`) and a random tape.
- For each same-weights proof, a batch layout and an algorithm that draws an online prover (`OnlineProver`). This algorithm is given the memory of the proof's batch prover (`HonestProvers.Memory`), and the secret and the random tape of the proof's reference weight set. -/
structure KeyedSystem.Provers (z : KeyedSystem) where
  provers : ∀ i, HonestProvers (z.iop i)
  Shared : Type
  draw : RandomizedAlgorithm Shared
  use : Shared → ∀ i, (provers i).Tape × Salts → (provers i).Tape × Salts
  Tape : Type
  committer : ∀ j, (z.comparison (z.committing j)).Safeguard →
      RandomizedAlgorithm
    (Committer (z.comparison (z.committing j)).safeguard × Tape)
  onlineProver : ∀ e, (provers (.inl (z.batchProverOf e))).Memory →
    (z.comparison (z.committing (z.referenceOf e))).Safeguard → Tape →
    RandomizedAlgorithm OnlineProver
  batchLayout : ∀ e, (z.comparison e).BatchLayout

/-! **The indexer of a keyed system.** It runs the indexers of the IOPs of all proving components in turn (`HolographicProtocol.generateKeys`, `allIndexers`). -/
def KeyedSystem.index (z : KeyedSystem) :
    DeterministicAlgorithm (Option (∀ i, (z.iop i).Keys)) := do
  let own i := (z.iop i).generateKeys
  let some first ← allIndexers (own <| .inl ·) | pure none
  let second ← allIndexers (own <| .inr ·)
  pure (second.map (Sum.rec first))

/-! **The proving steps of a keyed system.** A _proving step_ of a keyed system is one of the following: the _start step_ of a proving component, a _component step_, which is a batch step or renewal step of a proving component (`DisclosedStep`), or a same-weights proof. -/
inductive KeyedSystem.Step (z : KeyedSystem)
  | start (i : Fin z.batchProvers ⊕ Fin z.judges)
  | prove (i) (step : DisclosedStep (z.iop i))
  | compare (e : Fin z.comparisons)

/-! **The component steps of a proving component.** For a given proving component, this map returns its component steps, and nothing for other proving steps. -/
def KeyedSystem.Step.at {z : KeyedSystem} (i) :
    z.Step → Option (DisclosedStep (z.iop i))
  | .prove j step => if h : j = i then some (h ▸ step) else none
  | _ => none

/-! **The prover with a state of a keyed system.** Provers $H$ (`KeyedSystem.Provers`), a set of secrets and provability conditions define the following prover with a state (`StatefulProver`). Its instances are proving steps (`KeyedSystem.Step`), and its witnesses are lists of requests. It responds to a proving step with a digest, followed by the data of a step response of a batch prover (`StepAnswer`). For each reference weight set, a map on algorithms may also be given, which by default is the identity.

When the prover itself starts, it draws the shared randomness and publishes nothing. The following are done when a proving step first needs them, once for each proving component and once for each reference weight set, and the results are stored in the prover's state.

- A proving component is started with the shared randomness (`HonestProvers.startBatchProver`).
- The commit output for the secret of a reference weight set is computed, with an encoding prover from $H$ and fresh salts (`Encoding.commitOutput`). The map for this reference weight set is applied to the algorithm that computes this commit output.
The digest is that of the proving component's weights. The response to a start step has the published proof strings. At a component step, the proving component acts as a batch prover (`KeyedIOP.batchProver`).
For a same-weights proof, the digest is that of the weights of its batch prover. The empty request (`emptyRequest`) is proved as a batch (`HolographicProtocol.proveBatch`), with the empty committed index, on the first commit output for these weights and the commit output for the reference weights. The response has the published proof strings of both commit outputs, the batch string, and the client string and the opening for slot $0$.
A start step is always admitted. A component step has to be admitted by the proving component as a batch prover, after its earlier component steps, and in a restricted length variant its batch has to be provable. A same-weights proof is admitted if and only if it hasn't been made before. -/
def KeyedSystem.prover (z : KeyedSystem) (H : z.Provers)
    (secrets : Set z.Secrets) (Provable : ∀ i, (z.iop i).Provability)
    (run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) →
      RandomizedAlgorithm (CommitOutput × H.Tape) := fun _ A => A) :
    StatefulProver (∀ i, (z.iop i).Keys) Unit z.Step
      (Commitment × StepAnswer) :=
  let Z i := (z.component i).translated.batchProver (z.component i).IsValid
    (H.provers i) (z.component i).bound .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := z.Secrets × H.Shared ×
      (∀ i, Option (Publication × (H.provers i).Memory)) ×
      (∀ i, Option (H.provers i).Memory) ×
      (Fin z.references → Option (CommitOutput × H.Tape))
    start _ x := do
      pure ((), x, ← H.draw, fun _ => none, fun _ => none, fun _ => none)
    prove := fun keys (x, shared, first, latest, references) step requests =>
      let started i := (first i).elim
        ((H.provers i).startBatchProver (x.own i) (H.use shared i)) pure
      let released j := (references j).elim (run j do
        let (committer, ρ) ← H.committer j (x.reference j)
        let salts ← drawSalts 32
        pure (← withWorkFallback ((z.comparison
            (z.committing j)).safeguard.commitOutput
          (ofSafeguard := true) (linking := false)
          [] (x.reference j) committer salts salts), ρ)) pure
      match step with
      | .start i => do
        let made ← started i
        let ((C, strings), _) := made
        pure ((C, strings, []),
          x, shared, Function.update first i made, latest, references)
      | .prove i step => do
        let made ← started i
        let ((C, _), initial) := made
        let (answer, memory) ←
          (Z i).prove (keys i) ((latest i).getD initial) step requests
        pure ((C, answer), x, shared, Function.update first i made,
          Function.update latest i (some memory), references)
      | .compare e => do
        let j := z.referenceOf e
        let made ← started (.inl (z.batchProverOf e))
        let reference ← released j
        let (((C, _), initial), output, ρ) := (made, reference)
        let (_, _, _, own, _) := initial
        let outputs := (own.weights, output)
        let online ← H.onlineProver e initial (x.reference _) ρ
        let r := emptyRequest
        let (batch, readers) ← withWorkFallback ((z.comparison e).proveBatch
          (H.batchLayout e) {} outputs [(r.score :: r.prompt, r.output)]
          online (← drawSalts 40))
        pure ((C,
            { publishedStrings none outputs with batch }, [readers 0]),
          x, shared, Function.update first _ (some made), latest,
          Function.update references j reference)
    Admits x earlier step requests := match step with
      | .start _ => True
      | .prove i step => (Z i).Admits ⟨x.val.own i, trivial⟩
            (earlier.filterMap (·.at i)) step requests ∧
          ∀ batch ∈ step, let (p, _) := batch
            (z.component i).isRestricted ((z.iop i).indexOf p) →
              Provable i (x.val.own i) p requests
      | step => step ∉ earlier }

/-! **Passing proving steps of a keyed system.** Take secrets, a hash function, keys for all proving components, and a list of proving steps with responses. The proving steps _all pass_ if there are a digest and proof strings for each proving component, and a digest for each commitment and each reference weight set of the sharing map, such that all of the following holds.
- The response to a start step consists of the proving component's digest and proof strings, and the response to a component step has its digest.
- The proof strings have the given commit keys. They pass their check (`HolographicProtocol.checkPublished`) under the proving component's digest and the digest of its second secret, which they contain.
- With digest and proof strings as what the proving component publishes, the disclosed proofs of its component steps pass (`HolographicProtocol.DisclosedPass`).
- The two digests of a batch prover are those of the commitments that it is assigned.
- The digest of a reference weight set is a commitment to its secret, in the IOP of its committing proof (`HolographicProtocol.commitSafeguard`).
- The response to a same-weights proof has the digest of its batch prover, and one client string with an opening. With this opening, and the response's proof-string tuple with this client string put in, the empty request passes the full request check (`HolographicProtocol.checkAll`) under the digests of the batch prover and the reference weight set, at every batch layout and with the empty index key. -/
def KeyedSystem.AllPass (z : KeyedSystem) (x : z.Secrets)
    (hash : Hash) (keys : ∀ i, (z.iop i).Keys)
    (steps : List (z.Step × Commitment × StepAnswer)) : Prop :=
  ∃ (published : _ → Publication)
    (C : Fin z.commitments → Commitment) (M : Fin z.references → Commitment),
    (∀ i, let (own, strings) := published i
      (∀ a, (.start i, a) ∈ steps → a = (own, strings, [])) ∧
      (∀ step a, (.prove i step, a) ∈ steps →
        let (shown, _) := a; shown = own) ∧
      (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
      ((z.iop i).checkPublished (own, strings.safeguardCommitment)
        strings).evaluate hash = true ∧
      (z.iop i).DisclosedPass (x.own i) hash (keys i).commitKeys
        (keys i).indexKey
        { key := published i
          proofs := steps.filterMap fun (step, _, answer) =>
            (step.at i).map (·, answer) }) ∧
    (∀ i, let own := published (.inl i)
      own.commitment = C (z.commitmentOf i (ofSafeguard := false)) ∧
      own.strings.safeguardCommitment =
        C (z.commitmentOf i (ofSafeguard := true))) ∧
    (∀ j, ∃ randomness, M j = ((z.comparison (z.committing j)).commitSafeguard
      (x.reference j) randomness).evaluate hash) ∧
    (∀ e a, (.compare e, a) ∈ steps → let (shown, strings, pairs) := a
      shown = (published (.inl (z.batchProverOf e))).commitment ∧
      ∃ slotString opening, pairs = [(slotString, opening)] ∧
      ∀ p, (decides ((z.comparison e).checkAll shown (M (z.referenceOf e))
        emptyRequest (p, {}, { strings with slotString }) opening)).evaluate hash =
          true)

end Statements
