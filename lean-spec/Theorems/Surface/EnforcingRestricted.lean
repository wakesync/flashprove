-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing
import Proofs.Bridge.Enforcing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Restricted provers can enforce their proof bound.** Let $P$ be a restricted protocol (`ProtocolName`, "The published protocols" of STATEMENTS.html) with IOP $\Pi$ and indexer $\mathcal I$ (`HolographicIOP.generateKeys`), and $\mathsf b$ a proof bound, with $\mathsf b_{\mathsf{link}}$ renewals, that the proof bound of $P$ dominates (`ProofBound`). There is a simulator $\mathcal S$ (`StatefulSimulator`), whose algorithm at a batch step doesn't depend on the batch number (`BatchInstruction`), such that the following holds for all restricted provers ("The restricted provers" of STATEMENTS.html), with honest provers $\Phi$ and provability condition $\mathsf{Pvb}$ (`RestrictedProvers`). For $N \in \mathbb N$, take the bound-enforcing batch prover of $\Phi$ (`HolographicIOP.boundEnforcingProver`) for $\mathsf b$, correctly scored requests (`ExplicitProtocol.IsCorrectlyScored`) and $N$ proving steps. Its secrets $(x, u)$ have secrets $x$ of $\Pi$ and a list $u_h$ of requests for each batch number $h$. Let $Z_N$ be this prover under the condition (`StatefulProver.restrictedTo`) that $\mathsf{Pvb}(x, p, u_h)$ holds for each batch step $(p, h)$, with batch layout $p$, among the instruction and the earlier ones, refused or not.
Each $Z_N$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Write $\mathsf{Exec}$ for the sets of possible executions (`StatefulProver.possibleRuns`). For all $N$, hash functions $H$, with $K = \mathcal I^H$, secrets $(x, u)$, published values $\mathsf{pub}$ and lists $L$ of instructions with responses (`HolographicIOP.InstructionsPass`),
$$\begin{array}{l} (\mathsf{pub}, L) \in \mathsf{Exec}_{Z_N}(H, K, (x, u)) \\ \implies L \text{ passes for } \Pi, \mathsf b, x, H, K, \mathsf{pub}. \end{array}$$
For the pairs $(N, e)$ of a number of proving steps and an error in `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ link proofs, $Z_N$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$ with the error $e$ up to $2^{64}$ queries and any number of instances ($\infty$ in `errorUpTo`). -/
theorem restrictedBoundEnforcingProversAreZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
    name.IsRestricted →
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H ∈ (restrictedProvers files name).provers,
      let Y := P.iop.boundEnforcingProver P.IsCorrectlyScored H.toProvers bound
      let AllProvable : P.iop.Secrets × (ℕ → List ProofRequest) →
          List (BatchInstruction P.iop) → BatchInstruction P.iop → Unit → Prop
        | (x, batches), earlier, instruction, _ => ∀ p number,
          Sum.inl (some (p, number)) ∈ instruction :: earlier →
          H.Provable x p (batches number)
      let Z steps := (Y steps).restrictedTo AllProvable
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (x, batches) →
          P.iop.InstructionsPass bound x hash keys published instructions) ∧
      let Hidden steps error := (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links := by
  with_reducible_and_instances exact @Bridge.restrictedBoundEnforcingProversAreZeroKnowledge _ files name

end Statements.Surface
