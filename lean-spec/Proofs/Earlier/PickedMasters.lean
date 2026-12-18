-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceAnyRoots
import Proofs.Earlier.MasterService
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Picked equality verifier descriptions.** A _picked equality verifier description_ consists of a verifier description, an equality verifier description for it (`SameWeightsVerifierDescription`), and a record that the implementation defines. The record has the raw verifier descriptions and the printed class definition from which the programs read length variant $0$ and the equality verifier description, and these pass the programs' validity checks. As for a picked verifier description (`PickedVerifierDescription`), it also has byte strings that replace the labels and the descriptions of batches. The strings are arbitrary, except for a condition in the record (`KL.Final.Bonded`), which the check doesn't run: the master's commit-key label shows whether the equality verifier description names a model (`MasterComparison.Full`). -/
structure PickedEquality where
  verifierDescription : ParsedVerifierDescription
  equality : SameWeightsVerifierDescription verifierDescription
  record : KL.Final.Bonded false
  same : record.plan.setup = verifierDescription.variant 0 ∧
    record.root = equality.contents

/-! **The check of a picked equality verifier description.** Its _check_ runs a validity check of the implementation on these strings, like the check of hashes (`checkHashes`). It also checks an equality proof (`HolographicProtocol.checkEquality`) in the equality protocol with the picked labels of the weights, of their index and of the master, and the picked description of its batch (`HolographicProtocol.withSeparators`). Without an equality verifier description, the check is that the two commitments are equal. -/
def PickedEquality.check (G : Option PickedEquality)
    (master own : Commitment) (π : EqualityProof) :
    DeterministicAlgorithm Bool :=
  G.elim (pure (master = own)) fun G => do
    let R := G.record
    let P := G.equality.iop.withSeparators R.plan.frame R.frame
      R.plan.oneTime R.oneTime (fun _ => R.batch) (fun _ => [])
      R.plan.onceFrames
    pure ((← checkHashes.run R.tieOnce) &&
      (← P.checkEquality () master own π))

/-! **The contents of a master commitment.** The _contents_ of a master commitment are a commit-key label, a description of the comparison (`MasterComparison.description`), and for each master format (`ReferenceFormat`) a master matrix or nothing. -/
structure MasterContents where
  (label description : Bytes)
  matrix : ∀ M : ReferenceFormat, Option M.Secret

/-! **Weights that have given contents.** Let a picked verifier description $F$ be given (`PickedVerifierDescription`), with weights. A comparison _gives_ the contents if it has their description of the comparison, and the weights agree (`MasterComparison.Agrees`) with their matrix for its master format with their commit-key label.
Without a picked equality verifier description, the weights _have_ the contents if $F$ has their commit-key label for the weights, and the comparison of $F$ without an equality verifier description gives them.
With a picked equality verifier description $G$, the weights have the contents if $G$ has their commit-key label for the master, the comparison of $G$ gives them, and length variants $0$ of $G$ and $F$ have the same written form for the weights (`writtenForm`). -/
def MasterContents.Hold (X : MasterContents) (G : Option PickedEquality)
    (F : PickedVerifierDescription)
    (weights : List ℕ → Scalar) : Prop :=
  let Gives V (E : MasterComparison V) : Prop :=
    E.description = X.description ∧
      ∃ matrix ∈ X.matrix { E.master with label := X.label },
        E.Agrees weights matrix
  G.elim (F.label = X.label ∧ Gives F.verifierDescription none) fun G =>
    G.record.frame = X.label ∧
    Gives G.verifierDescription (some G.equality) ∧
    writtenForm (G.verifierDescription.contents 0) false =
      writtenForm (F.verifierDescription.contents 0) false

/-! **Soundness for any verifier description under a master commitment.** Let an extractor $\mathcal E$ map a commitment and a query log to contents (`MasterContents`), and let $\mathcal E_1$ and $\mathcal E_2$ be extractors for all verifier descriptions (`Extractors`). FlashProve is _sound for any verifier description under a master commitment with_ these and error $\varepsilon$ if the following holds.
An adversary has three stages as before (`SoundUnderMaster`). The first returns a master commitment $M$. The second returns commitments $C$ and $C'$, an equality proof, and a picked equality verifier description (`PickedEquality`) or none. The third sends a picked verifier description $F$ and a request by slot (`SlotRequest`) with each proof.
The first stage has the query log $Q$, and the first two have the joined log $R$. The check is run on $M$ and $C$ (`PickedEquality.check`). The replies are as in soundness for any verifier description (`SoundForAnyVerifierDescription`), under $C$, except that bits don't pass unless the proof names $C'$.
Except with probability at most $\varepsilon(n_1 + n_2 + n_3, k)$, if the check passes, the following holds for each message and each prompt $x$ in its reply. The output is valid with $x$ for weights $w = \mathcal E_1(F, C, R)$, which have the contents $\mathcal E(M, Q)$ (`MasterContents.Hold`). If the proof names $C'$, then $\mathcal E_2(F, C', R)$ is a safeguard $g$, and bits that pass at the client's slot are those of $w$ and $g$. -/
def SoundForAnyVerifierDescriptionUnderMaster
    (extractor : Commitment → Trace → MasterContents)
    (own : Extractors PickedVerifierDescription.iop)
    (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n₁ n₂ n₃ k : ℕ) (State : Type)
    (first : RandomizedAlgorithm (Commitment × State))
    (second : State → RandomizedAlgorithm
      ((Commitment × Commitment) × EqualityProof ×
        Option PickedEquality × State))
    (third : State → AdaptiveAdversary
      (Σ F : PickedVerifierDescription,
        Submission × F.iop.Proof × SlotRequest)
      (List (List Token) × Bool)),
    first.QueryBound n₁ → (∀ state, (second state).QueryBound n₂) →
    (∀ state, (third state).Bound n₃ k) →
    Prob (do
        let ((M, state), Q) ← first.withTrace
        let (((C, C'), π, G, state), Q') ←
          (second state).withTrace
        let passes ← (PickedEquality.check G M C π).toRandomized
        let run ← (third state).run fun ⟨F, r, proof, b⟩ => do
          unless ← F.validateDigests do return ([], false)
          let named := proof.2.2.safeguardCommitment
          let (prompts, yes) ← F.iop.bothChecks C named r proof b
          pure (prompts, named = C' && yes)
        pure (passes →
          ∀ F r proof b prompts yes,
          (⟨F, r, proof, b⟩, prompts, yes) ∈ run →
          ∀ x ∈ prompts, ∃ w ∈ own.weights F C (Q ++ Q'),
            (extractor M Q).Hold G F (arrayOf w.1) ∧
            F.iop.ValidOutput w x r.output ∧
            (proof.2.2.safeguardCommitment = C' →
              ∃ g ∈ own.safeguard F C' (Q ++ Q'),
                yes → b.slot = slotNumber proof.2.2.slotString →
                  b.bits = F.iop.bits proof.1 w g x r.output)))
      {holds | ¬ holds} ≤ ε (n₁ + n₂ + n₃) k

end Statements
