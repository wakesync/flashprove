-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.CommitAndProve
import Statements.Compiled
import Statements.FinalStatements
import Statements.SpecOnTensors
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **An IOP as a commit-and-prove argument.** Take a keyed IOP (`KeyedIOP`) with IOP $\Pi$, a model class on tensors (`SpecOnTensors`), and honest provers $H_s$ (`HonestProvers`) for each pair of secrets $s$. They give the following argument (`IndexedArgument`).

An index is a pair of secrets, and an instance is a batch layout with a request. Witnesses and public parameters are trivial. A batch layout _supports_ a request that is well formed for $\Pi$ and can form a batch alone, as in `KeyedIOP.compiled`. An index and an instance are in the relation if the batch layout supports the request, and the request is satisfied for the model class and the tensors of the secrets (`tensorRelation`, `IndexedRelation.Holds`).
At $s$, the committer draws one random tape and one table of salts, and uses them as in `HonestProvers.commitOutputs`. The verifier key consists of both commitments (`HolographicProtocol.commit`, `HolographicProtocol.commitSafeguard`). The prover key consists of $s$, the random tape and the salts.
$H_s$ proves the request alone (`HonestProvers.proveAlone`).
The verifier tests that the batch layout supports the request, and performs the full request check (`HolographicProtocol.checkAll`). -/
def KeyedIOP.commitAndProve (I : KeyedIOP D)
    (spec : SpecOnTensors)
    (H : I.iop.Secrets → HonestProvers I.iop) :
    let Serves p (r : ProofRequest) :=
      I.iop.WellFormed (0 :: r.prompt) r.output ∧
        I.iop.Admitted p [⟨r.prompt, r.output, 0⟩]
    IndexedArgument
      { Index := I.iop.Secrets
        Instance := I.iop.BatchLayout × ProofRequest
        Witness := Unit, PublicParameters := Unit
        Holds := fun (w, g) (p, r) _ => Serves p r ∧
          (spec.IsModel (I.weights w) ∧ spec.AreConstraints (I.safeguard g) ∧
            spec.IsValid (I.weights w) (I.safeguard g) r)
        publicParameters _ := () }
      (Commitment × Commitment) ((IndexKey × ProofStrings) × Bytes) :=
  let P := I.iop
  { ProverKey := Σ s, (H s).Tape × Salts
    commit (s : P.Secrets) := do
      let ρ ← (H s).sampleTape
      let salts ← drawSalts 32
      let (first, second) := (H s).committers s ρ none
      let C ← (P.commit s.weights (first.randomness, salts)).toRandomized
      let C' ← (P.commitSafeguard s.safeguard (second.randomness,
        fun (group, index) => salts (4 + group, index))).toRandomized
      pure ((C, C'), ⟨s, ρ, salts⟩)
    prove := fun ⟨s, ρ⟩ (p, r) _ => (H s).proveAlone s ρ p r
    verify := fun (C, C') (p, r) (π, opening) =>
      (decides (α := Unit) do
        guard (P.WellFormed (0 :: r.prompt) r.output ∧
          P.Admitted p [⟨r.prompt, r.output, 0⟩])
        P.checkAll C C' r (p, π) opening).toRandomized }

/-! **An IOP as an argument system of the first version.** Take a keyed IOP (`KeyedIOP`) with IOP $\Pi$, a model class on tensors (`SpecOnTensors`), honest provers $H$ (`HonestProvers`), a score and a safeguard. They give the following argument system (`FlashProve0160.ArgumentSystem`).

Oracle algorithms are copied step by step into the first version's types.
The weights and the next token are those of $\Pi$. Public parameters are trivial.
The committer draws a random tape and salts, and commits to the weights (`HolographicProtocol.commit`).
A proof consists of a proof for $\Pi$, safeguard bits and an opening. The prover forms a request from prompt, output, the score and the safeguard number for the weights and the given safeguard (`SpecOnTensors.bits`), and takes the batch layout that $H$ has for it. If the request is valid (`SpecOnTensors.IsValid`) and well formed for $\Pi$, it is proved alone (`HonestProvers.proveAlone`). Otherwise the proof has this batch layout, and everything else in it is empty (`ProofStrings.empty`).
The verifier performs the full request check (`HolographicProtocol.checkAll`) at this score, with the safeguard bits of the proof and the commitment to a safeguard that it names. -/
def KeyedIOP.firstVersion (I : KeyedIOP D)
    (spec : SpecOnTensors)
    (H : HonestProvers I.iop) (score : ℕ) (g : I.iop.Safeguard) :
    FlashProve0160.ArgumentSystem :=
  let P := I.iop
  let randomized {α : Type} (a : RandomizedAlgorithm α) :
      FlashProve0160.RandomizedAlgorithm α :=
    a.rec .done (fun x _ => .query x) fun n _ => .sample n
  let deterministic {α : Type} (a : DeterministicAlgorithm α) :
      FlashProve0160.DeterministicAlgorithm α :=
    a.rec .done fun x _ => .query x
  { Weights := P.Weights
    nextToken := P.nextToken
    PublicParameters := Unit, publicParameters _ := ()
    CommitmentRandomness := H.Tape × Salts
    sampleCommitmentRandomness := randomized do
      pure (← H.sampleTape, ← drawSalts 32)
    commit := fun w (ρ, salts) => deterministic <|
      P.commit w ((H.modelCommitter w ρ none).randomness, salts)
    Proof := P.Proof × ℕ × Bytes
    prove w ρ x y := randomized do
      let (W, G) := (I.weights w, I.safeguard g)
      let p := H.alone (score :: x, y)
      let r : ProofRequest := ⟨x, y, score, spec.bits W G ⟨x, y, score, 0⟩⟩
      if spec.IsValid W G r ∧ P.WellFormed (0 :: x) y then
        let (π, opening) ← H.proveAlone (w, g) ρ p r
        pure ((p, π), r.bits, opening)
      else pure ((p, {}, .empty), 0, [])
    verify := fun C x y (π, bits, opening) => deterministic <|
      decides (P.checkAll C π.strings.safeguardCommitment
        ⟨x, y, score, bits⟩ π opening) }

end Statements
