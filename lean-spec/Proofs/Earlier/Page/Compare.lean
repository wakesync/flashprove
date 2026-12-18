-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.CommitAndProve
import Statements.DecodingRules
import Statements.Code.Earlier.Explicit
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **An IOP as a commit-and-prove argument.** Take an IOP $\Pi$ (`HolographicProtocol`), a condition that says which requests are valid for given secrets, and honest provers $H$ (`HonestProvers`). They give the following argument (`IndexedArgument`).

An index is a pair of secrets, and an instance is a batch layout with a request. Witnesses and public parameters are trivial. A batch layout _supports_ a request that is well formed for $\Pi$ and can form a batch alone, as in `HolographicProtocol.compile`. An index and an instance are in the relation if the batch layout supports the request and the request is valid for the secrets.
The committer draws one random tape and one table of salts, and uses them as in `HonestProvers.commitOutputs`. The verifier key consists of both commitments (`HolographicProtocol.commit`, `HolographicProtocol.commitSafeguard`). The prover key consists of the secrets, the random tape and the salts.
$H$ proves the request alone (`HonestProvers.proveAlone`).
The verifier tests that the batch layout supports the request, and performs the full request check (`HolographicProtocol.checkAll`). -/
def HolographicProtocol.commitAndProve (P : HolographicProtocol)
    (IsValid : P.Secrets → ProofRequest → Prop) (H : HonestProvers P) :
    IndexedArgument
      { Index := P.Secrets
        Instance := P.BatchLayout × ProofRequest
        Witness := Unit, PublicParameters := Unit
        Holds := fun s (p, r) _ => (P.WellFormed (0 :: r.prompt) r.output ∧
          P.Admitted p [⟨r.prompt, r.output, 0⟩]) ∧ IsValid s r
        publicParameters _ := () }
      (Commitment × Commitment) ((IndexKey × ProofStrings) × Bytes) :=
  { ProverKey := P.Secrets × H.Tape × Salts
    commit (s : P.Secrets) := do
      let ρ ← H.sampleTape
      let salts ← drawSalts 32
      let (first, second) := H.committers s ρ none
      let C ← (P.commit s.weights (first.randomness, salts)).toRandomized
      let C' ← (P.commitSafeguard s.safeguard (second.randomness,
        fun (group, index) => salts (4 + group, index))).toRandomized
      pure ((C, C'), s, ρ, salts)
    prove := fun (s, drawn) (p, r) _ => H.proveAlone s drawn p r
    verify := fun (C, C') (p, r) (π, opening) =>
      (decides (α := Unit) do
        guard (P.WellFormed (0 :: r.prompt) r.output ∧
          P.Admitted p [⟨r.prompt, r.output, 0⟩])
        P.checkAll C C' r (p, π) opening).toRandomized }

/-! **An IOP as an argument system of the first version.** Take an IOP $\Pi$ (`HolographicProtocol`), a condition that says which requests are valid for given secrets, honest provers $H$ (`HonestProvers`), a score and a safeguard. They give the following argument system (`FlashProve0160.ArgumentSystem`).

Oracle algorithms are copied step by step into the first version's types.
The weights and the next token are those of $\Pi$. Public parameters are trivial.
The committer draws a random tape and salts, and commits to the weights (`HolographicProtocol.commit`).
A proof consists of a proof for $\Pi$, safeguard bits and an opening. The prover forms a request from prompt, output, the score and safeguard bits. Read as a number, these are the least that make the request valid for the weights and the safeguard, or $0$ if none do. It takes the batch layout that $H$ has for the request. If the request is valid and well formed for $\Pi$, it is proved alone (`HonestProvers.proveAlone`). Otherwise the proof has this batch layout, and everything else in it is empty (`ProofStrings.empty`).
The verifier performs the full request check (`HolographicProtocol.checkAll`) at this score, with the safeguard bits of the proof and the commitment to a safeguard that it names. -/
def HolographicProtocol.firstVersion (P : HolographicProtocol)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : HonestProvers P) (score : ℕ) (g : P.Safeguard) :
    FlashProve0160.ArgumentSystem :=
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
      let bits := sInf {n | IsValid (w, g) ⟨x, y, score, n⟩}
      let p := H.alone (score :: x, y)
      if IsValid (w, g) ⟨x, y, score, bits⟩ ∧ P.WellFormed (0 :: x) y then
        let (π, opening) ← H.proveAlone (w, g) ρ p ⟨x, y, score, bits⟩
        pure ((p, π), bits, opening)
      else pure ((p, {}, .empty), 0, [])
    verify := fun C x y (π, bits, opening) => deterministic <|
      decides (P.checkAll C π.strings.safeguardCommitment
        ⟨x, y, score, bits⟩ π opening) }

end Statements
