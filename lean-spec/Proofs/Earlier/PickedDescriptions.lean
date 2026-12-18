-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PickedDescriptions
import Proofs.Earlier.BatchNames
import Proofs.Earlier.Framings
import Proofs.Earlier.ModelSpecClaims
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Picked verifier descriptions.** A _picked verifier description_ $F$ consists of the following.

There is a verifier description (`ParsedVerifierDescription`) with one length variant. There are also named byte strings, and possibly a _printed class definition_, which describes the model and the safeguard, from which, with some tokenizer's file, the verifier program reads this length variant.
There are seven byte strings, and possibly two labels for the indices of the commit IOPs. The only condition is that the indices are apart (`HolographicProtocol.IndicesApart`) in the protocol with these strings (`ParsedVerifierDescription.iopWith`), which the verifier can see. -/
structure PickedVerifierDescription where
  verifierDescription : ParsedVerifierDescription
  single : verifierDescription.last = 0
  texts : KL.Main.Sources
  statement : Option String
  read : ∃ pin tokens,
    (verifierDescription.variant 0).Read pin texts statement tokens
  (label label' proofLabel proofLabel' : Bytes)
  (description indexLabel specDigest : Bytes)
  commitIndexLabels : Option (Bytes × Bytes)
  apart : (verifierDescription.iopWith ⟨label, label', proofLabel,
    proofLabel', fun _ => description, fun _ => indexLabel,
    fun _ => specDigest, commitIndexLabels⟩).IndicesApart

/-! **The labelling of a picked verifier description.** The strings form a labelling (`DomainSeparators`). These are the _picked_ labels, description and digest. -/
abbrev PickedVerifierDescription.labelling
    (F : PickedVerifierDescription) : DomainSeparators :=
  ⟨F.label, F.label', F.proofLabel, F.proofLabel', fun _ => F.description,
    fun _ => F.indexLabel, fun _ => F.specDigest, F.commitIndexLabels⟩

/-! **The protocol of a picked verifier description.** The _protocol_ of $F$ is that of its verifier description with this labelling (`ParsedVerifierDescription.iopWith`). -/
def PickedVerifierDescription.iop (F : PickedVerifierDescription) :
    HolographicProtocol :=
  F.verifierDescription.iopWith F.labelling

/-! **The validity check of digests.** The _validity check of digests_ of $F$ is the check of hashes (`checkHashes`) with the picked strings, the titles of the two parts of the printed class definition of $F$ (`partTitle`) and this printed class definition itself. -/
def PickedVerifierDescription.validateDigests
    (F : PickedVerifierDescription) :
    DeterministicAlgorithm Bool :=
  let contents := F.verifierDescription.contents 0
  checkHashes contents F.texts F.labelling
    (F.statement.map (partTitle contents false))
    (F.statement.map (partTitle contents true)) F.statement

/-! **Extractors for a family of protocols.** _Extractors for a family_ of protocols $\Pi_F$ are maps $\mathcal E$ and $\mathcal E'$ from an index $F$, a commitment and a query log to weights and to a safeguard of $\Pi_F$, or to nothing. _Extractors for all verifier descriptions_ are those for the protocols of picked verifier descriptions. -/
structure Extractors {D : Type} (iop : D → HolographicProtocol) where
  weights : ∀ F, Commitment → Trace → Option (iop F).Weights
  safeguard : ∀ F, Commitment → Trace → Option (iop F).Safeguard

/-! **Soundness for any verifier description.** Let a family of protocols (`HolographicProtocol`) be indexed by verifier descriptions $F$. Let each $F$ have an algorithm that accepts or rejects, its _validity check of digests_, and extractors $\mathcal E(F, \cdot)$ and $\mathcal E'(F, \cdot)$ for its weights and its safeguard. The protocols are _sound for any verifier description_ with these extractors and errors $\varepsilon_l$ if, for every $l$, the following game (`Game`) is hard with error $\varepsilon_l$ (`Game.Hard`).
The committer returns a commitment $C$ and further commitments $C'_1, \dots, C'_l$, with query log $Q$. A message consists of a verifier description $F$, a submission (`Submission`), a proof and a request by slot (`SlotRequest`).
If $F$ passes the validity check of digests, the reply is the results of the two checks (`HolographicProtocol.bothChecks`) under $C$ and the commitment to a safeguard that the proof names. Otherwise nothing is accepted or passes.
The adversary wins unless the following holds for each message and each prompt $x$ in its reply. The output is valid with $x$ for weights $w = \mathcal E(F, C, Q)$. If the proof names $C'_j$, then $\mathcal E'(F, C'_j, Q)$ is a safeguard $g$, and bits that pass at the client's slot (`slotNumber`) are those of $w$ and $g$ on $x$ and the output, at the proof's batch layout. Neither check tests that score and temperature are allowed, and what is allowed stands in $F$, which the adversary picks. -/
def SoundForAnyVerifierDescription {Files : Type}
    (test : Files → DeterministicAlgorithm Bool)
    (P : Files → HolographicProtocol)
    (E : ∀ F, Commitment → Trace → Option (P F).Weights)
    (E' : ∀ F, Commitment → Trace → Option (P F).Safeguard)
    (ε : (l queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ l : ℕ, Game.Hard (ε := ε l)
    { Commitments := Commitment × (Fin l → Commitment)
      Message := Σ F, Submission × (P F).Proof × SlotRequest
      Reply := List (List Token) × Bool
      replyTo := fun (C, _) ⟨F, r, proof, b⟩ => do
        unless ← test F do return ([], false)
        (P F).bothChecks C proof.2.2.safeguardCommitment r proof b
      Wins := fun (C, C') Q run =>
        ¬ ∀ F r proof b prompts passes,
        (⟨F, r, proof, b⟩, prompts, passes) ∈ run →
        ∀ x ∈ prompts, ∃ w ∈ E F C Q,
          (P F).ValidOutput w x r.output ∧
          ∀ j, proof.2.2.safeguardCommitment = C' j →
            ∃ g ∈ E' F (C' j) Q,
              passes → b.slot = slotNumber proof.2.2.slotString →
                b.bits = (P F).bits proof.1 w g x r.output }

/-! **Binding for any verifier description.** Let verifier descriptions have a validity check of digests, and let a commitment be computed from a verifier description, a secret and randomness. It is _binding for any verifier description_ with an extractor $\mathcal E$ and error $\varepsilon$ if the following holds.
Let $\mathcal C$ be a committer that makes at most $n$ hash queries and returns a commitment $C$ and a state. Let $\mathcal O$ be an opener that gets this state, makes at most $n'$ hash queries and returns a verifier description $F$, a secret and randomness.
First $\mathcal C$ runs, with query log $Q$. Then $\mathcal O$ runs, then the validity check of digests on $F$, and then the commitment is computed from what $\mathcal O$ returned.
With probability at most $\varepsilon(n + n')$, the validity check passes, this commitment is $C$, and $\mathcal E(F, C, Q)$ is not the secret. -/
def BindsForAnyVerifierDescription {Files : Type}
    {Secret Randomness : Files → Type}
    (test : Files → DeterministicAlgorithm Bool)
    (commit : ∀ F, Secret F → Randomness F →
      DeterministicAlgorithm Commitment)
    (extractor : ∀ F, Commitment → Trace → Option (Secret F))
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Commitment × State))
    (opener : State →
      RandomizedAlgorithm (Σ F, Secret F × Randomness F)),
    committer.QueryBound n → (∀ state, (opener state).QueryBound n') →
    Prob (do
        let ((C, state), Q) ← committer.withTrace
        let ⟨F, secret, randomness⟩ ← opener state
        let passed ← (test F).toRandomized
        let recomputed ← (commit F secret randomness).toRandomized
        pure (passed = true ∧ recomputed = C ∧
          extractor F C Q ≠ some secret))
      {won | won} ≤ ε (n + n')

/-! **The error with several safeguards.** With $l$ commitments to safeguards, the error is `errorForAnyProtocol` if $l \le 7$. Each further group of up to $7$ adds a quarter of the third term, which is for collisions. -/
def errorWithSafeguards (l n k : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ)
  errorForAnyProtocol n k +
    ((l - 1) / 7 : ℕ) * (8 * (m + 1) * (m + 2) / 2 ^ 256)

end Statements
