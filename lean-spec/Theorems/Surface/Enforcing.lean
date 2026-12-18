-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Boxes
import Statements.Surface.Enforcing
import Proofs.Bridge.Enforcing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL

/-! **Batch provers with opened slots are complete and zero knowledge.** Let $P$ be a published protocol (`ProtocolName`) with IOP $\Pi$ and indexer $\mathcal I$ (`HolographicIOP.generateKeys`), and $\mathsf b$ a proof bound, with $\mathsf b_{\mathsf{link}}$ renewals, that the proof bound of $P$ dominates (`ProofBound`). There is one simulator $\mathcal S$ (`StatefulSimulator`) such that the following holds for all specified provers (`ExplicitProtocol`). Take their batch prover (`HolographicIOP.batchProver`) for $\mathsf b$ and valid requests (`ExplicitProtocol.IsValid`). Let $Z$ be this prover with opened slots (`StatefulProver.openingSlots`), where a witness is its own list of requests and proving steps are extended as in `DisclosedStep.disclosing`.
For all hash functions $H$ and secrets $x$, with $K = \mathcal I^H$, the proving steps of each possible execution of $Z$ under $H$, $K$ and $x$ (`StatefulProver.possibleRuns`) pass (`HolographicIOP.OpenedPass`) for $x$, $H$, $K$ and its published value.
For the pairs $(N, e)$ of a number of proving steps and an error in `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ link proofs, $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$ with the error $e$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem publishedSlotOpeningIsZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound → ∃ simulator, ∀ H ∈ P.provers,
      let Z := (P.iop.batchProver P.IsValid H bound).openingSlots id
        DisclosedStep.disclosing
      (∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x published steps, (published, steps) ∈ Z.possibleRuns hash keys x →
          P.iop.OpenedPass x hash keys published steps) ∧
      let Hidden (steps : ℕ) error := Z.IsZeroKnowledge P.iop.generateKeys
        simulator (errorUpTo steps error)
      HoldsWithBatchErrors Hidden bound.links := by
  with_reducible_and_instances exact @Bridge.publishedSlotOpeningIsZeroKnowledge files name

/-! **Bound-enforcing batch provers are complete, apart from the check of permitted scores, and zero knowledge.** Let $P$ be a published protocol (`ProtocolName`) with IOP $\Pi$ and indexer $\mathcal I$ (`HolographicIOP.generateKeys`), and $\mathsf b$ a proof bound, with $\mathsf b_{\mathsf{link}}$ renewals, that the proof bound of $P$ dominates (`ProofBound`). There is a simulator $\mathcal S$ (`StatefulSimulator`), whose algorithm at a batch step doesn't depend on the batch number (`BatchInstruction`), such that the following holds for all specified provers (`ExplicitProtocol`). For $N \in \mathbb N$, let $Z_N$ be their bound-enforcing batch prover (`HolographicIOP.boundEnforcingProver`) for $\mathsf b$, correctly scored requests (`ExplicitProtocol.IsCorrectlyScored`) and $N$ proving steps.
Each $Z_N$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Write $\mathsf{Exec}$ for the sets of possible executions (`StatefulProver.possibleRuns`). For all $N$, hash functions $H$, with $K = \mathcal I^H$, secrets $(x, u)$ of $Z_N$ with $x$ secrets of $\Pi$, published values $\mathsf{pub}$ and lists $L$ of instructions with responses (`HolographicIOP.InstructionsPass`),
$$\begin{array}{l} (\mathsf{pub}, L) \in \mathsf{Exec}_{Z_N}(H, K, (x, u)) \\ \implies L \text{ passes for } \Pi, \mathsf b, x, H, K, \mathsf{pub}. \end{array}$$
For the pairs $(N, e)$ of a number of proving steps and an error in `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ link proofs, $Z_N$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$ with the error $e$ up to $2^{64}$ queries and any number of instances ($\infty$ in `errorUpTo`). -/
theorem publishedBoundEnforcingProversAreZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H ∈ P.provers,
      let Z := P.iop.boundEnforcingProver P.IsCorrectlyScored H bound
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (x, batches) →
          P.iop.InstructionsPass bound x hash keys published instructions) ∧
      let Hidden steps error := (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links := by
  with_reducible_and_instances exact @Bridge.publishedBoundEnforcingProversAreZeroKnowledge files name

/-! **Bound-enforcing batch provers may open slots at any later time.** Let $P$ be a published protocol ("The published protocols" of STATEMENTS.html) with IOP $\Pi$ and indexer $\mathcal I$ (`HolographicIOP.generateKeys`), and $b'$ its map of slot bits ("The published slot bits" of STATEMENTS.html, `HolographicIOP.slotOpeningProver`).
Let $q$ be the number of revealed names in the constraint blocks of the model class, those of decoding rules included (`KL.Dsl.Constraints`). All values of $b'$ are less than $2^{q + 1}$. Let $\mathsf b$ be a proof bound, with $\mathsf b_{\mathsf{link}}$ renewals, that the proof bound of $P$ dominates (`ProofBound`). For $N \in \mathbb N$, let $Z_N$ range over the slot-opening provers for $b'$ and specified provers (`ExplicitProtocol`), with $\mathsf b$, correctly scored requests (`ExplicitProtocol.IsCorrectlyScored`) and $N$ proving steps.
Each $Z_N$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Take a hash function $H$, the keys $K = \mathcal I^H$ and a possible execution of $Z_N$ (`StatefulProver.possibleRuns`). Without the opened slots (`leftEntries`), it is a possible execution of the bound-enforcing batch prover for the same data, keys and secrets (`HolographicIOP.boundEnforcingProver`).
Take a position $i$, a batch layout $p$, a slot $j$ and safeguard bits $\beta$ such that $(i, p, j, \beta)$ is an opened slot in this possible execution, with response $a$. Proving step $i$ is a batch step at $p$, and its response $a'$ satisfies $a' = \bot \iff a = \bot$. If $a \ne \bot$, the following holds.

- $a$ has the commitment and the proof-string tuple $\Psi$ (`Publication`) of $a'$ and one opening $o$, with an empty slot string. For some safeguard bits $\beta'$, $(j, \beta', o)$ passes the check without prompt and output (`HolographicIOP.checkWithoutMessages`) at $H$ (`Check.Passes`), for the published commitments and the proof of $p$, its verifier key and $\Psi$.
- If the batch of step $i$ has at slot $j$ a request $r$ with safeguard bits $\beta_r$ whose prompt and output are well formed for $\Pi$, then $\beta' = \beta = \beta_r$.
- If a disclosure instruction $(i, p, j, r')$, with any request $r'$, is answered, it gets the opening $o$, and a slot string that names $j$ (`slotNumber`).
There is one simulator $\mathcal S$ (`StatefulSimulator`), whose algorithm for a batch step doesn't depend on the batch number (`BatchInstruction`), such that the following holds. For the pairs $(N, e)$ of a number of proving steps and an error in `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ link proofs, each $Z_N$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$ with the error $e$ up to $2^{64}$ queries and any number of instances ($\infty$ in `errorUpTo`). -/
theorem publishedLateSlotOpeningIsZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let protocol := publishedProtocols files name
    let P := protocol.iop
    let bitsAt := publishedSlotBits files name
    (let revealed (block : Dsl.Constraints) := block.reveal.length
    ∀ p x messages slot, bitsAt p x messages slot <
      2 ^ ((protocol.spec.blocks.map revealed).sum + 1)) ∧
    ∀ bound, name.claim.bound.Covers bound →
    let Z (H : P.Provers) steps := P.slotOpeningProver
      protocol.IsCorrectlyScored bitsAt H bound steps
    (∀ H ∈ protocol.provers, ∀ steps,
      (Z H steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, let keys := P.generateKeys.evaluate hash
      ∀ x named C C' first proofs, (((C, C'), first), proofs) ∈
          (Z H steps).possibleRuns hash keys (x, named) →
        let instructions := leftEntries proofs
        (((C, C'), first), instructions) ∈ (P.boundEnforcingProver
          protocol.IsCorrectlyScored H bound steps).possibleRuns hash keys
            (x, named) ∧
        let stringsOf : StepAnswer × Bytes → Commitment × SharedProof
          | ((strings, _), _) => strings
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number earlier,
          (leftEntries instructions)[i]? = some (some (p, number), earlier) ∧
          earlier.map stringsOf = answer.map stringsOf ∧
          ∀ a ∈ answer, let (((_, strings), parts), _) := a
            ∃ opening read, parts = [([], opening)] ∧
            (P.checkWithoutMessages C C' ⟨slot, read, opening⟩
              ⟨p, keys.verifierKey p, strings⟩).Passes hash ∧
            (∀ r ∈ (named number)[slot]?, P.WellFormed r.prompt r.output →
              read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, parts), _) := disclosed
              ∃ slotString, parts = [(slotString, opening)] ∧
                slotNumber slotString = slot) ∧
    ∃ simulator : StatefulSimulator ..,
      (∀ state p number number',
        let S number := simulator.simulateProof state
          (.inl (.inl (some (p, number))))
        S number = S number') ∧
      ∀ H ∈ protocol.provers,
      let Hidden steps error := (Z H steps).IsZeroKnowledge P.generateKeys
        simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links := by
  with_reducible_and_instances exact @Bridge.publishedLateSlotOpeningIsZeroKnowledge files name

/-! **Disclosing a request or opening a slot needs no queries.** Let $N \in \mathbb{N}$. Every bound-enforcing batch prover for $N$ proving steps (`HolographicIOP.boundEnforcingProver`) has the activity bound $N$ (`StatefulProver.WorksAtMost`) for the set of disclosure instructions (`BatchInstruction`). Every slot-opening prover for $N$ proving steps (`HolographicIOP.slotOpeningProver`) has the activity bound $N$ for the set of instances that aren't proving steps. -/
theorem disclosingAndOpeningNeedNoQueries (P : HolographicIOP)
    (IsValid bitsAt H bound) (steps : ℕ) :
    (P.boundEnforcingProver IsValid H bound steps).WorksAtMost
      (.range .inr) steps ∧
    (P.slotOpeningProver IsValid bitsAt H bound steps).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ steps := by
  with_reducible_and_instances exact @Bridge.disclosingAndOpeningNeedNoQueries P IsValid bitsAt H bound steps

/-! **Missing proofs are rejected, and requests that are admitted alone are admitted together.** Take any IOP and any hash function. If the batch string is empty, a proof doesn't pass the full request check (`HolographicIOP.checkAll`), and the verifier of a request rejects a shared proof (`HolographicIOP.verifyRequest`), whatever the other inputs are.
Let $P$ be a protocol (`ExplicitProtocol`) whose batches conform to batch shapes (`ExplicitProtocol.FormsBatches`), and $Z$ a batch prover for its IOP (`HolographicIOP.batchProver`), with proof bound $\mathsf b$ and any condition for valid requests. Let $\mathsf{Adm}_Z$ be its admission predicate (`StatefulProver`). Take secrets $x$, earlier proving steps $\bar y$ after which $\mathsf b$ admits a batch step (`ProofBound`), a batch layout $p$, $l \in \mathbb N$, and a list $D = ((i_j, r_j))_{j < l}$ of distinct slots $i_j$ with requests $r_j$. Then, with $u$ ranging over witnesses,
$$\begin{array}{l} \big(\forall j < l\ \exists u :\ \mathsf{Adm}_Z(x, \bar y, (p, ((i_j, r_j))), u)\big) \\ \implies \exists u :\ \mathsf{Adm}_Z(x, \bar y, (p, D), u). \end{array}$$ -/
theorem missingProofsAreRejected :
    (∀ (P : HolographicIOP) hash r,
      (∀ C C' (proof : P.Proof) part, proof.shared.batch = [] →
        ¬ (P.checkAll C C' r proof part).Passes hash) ∧
      ∀ p key cm cm' copy copy' part, (P.verifyRequest p key cm cm' r
        (copy, copy', []) part).evaluate hash = false) ∧
    ∀ (P : ExplicitProtocol) shapes, P.FormsBatches shapes →
    ∀ IsValid H bound x earlier p (kept : List (ℕ × ProofRequest)),
      let Z := P.iop.batchProver IsValid H bound
      let (slots, _) := kept.unzip
      bound.Admits earlier (ProvingStep.prove p kept) → slots.Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (.prove p [item]) batch) →
      ∃ batch, Z.Admits x earlier (.prove p kept) batch := by
  with_reducible_and_instances exact @Bridge.missingProofsAreRejected

end Statements.Surface
