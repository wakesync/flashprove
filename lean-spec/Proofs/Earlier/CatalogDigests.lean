-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Masters
import Proofs.Earlier.Together
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness of a catalog on digests.** Let a catalog be given, with comparisons and extractors $\mathcal E_i$ and $\mathcal E'_i$ as in `SoundOnRequestsUnderMaster`. It is _binding and sound on digests_ with error $\varepsilon$ if five checks are rarely fooled (`RarelyFooledAfter`). All keys of all members are made in order (`HolographicProtocol.makeKeys`, `inOrder`). The committer names a digest $M$ and a digest $C'_i$ for each member $i$. The answer names a member $i$, and the check reads $M$, $C'_i$ and the strings of this member alone. If no comparison has an equality verifier description, $M$ is the commitment to the weights that the members share.
An answer about the weights begins with a digest $C$ and an equality proof, and the check begins with the comparison's check on $M$ and $C$ (`MasterComparison.check`). Weights are _tied_ if they agree with $\mathcal E_i(M, Q)$ (`MasterComparison.Agrees`).
A commit string passes for $C$ (`Encoding.passes`) and no weights are tied, or one passes for $C'_i$ and $\mathcal E'_i(C'_i, Q)$ is nothing.
Weights and randomness give the commitment $C$ (`HolographicProtocol.commit`) and the weights aren't tied, or a safeguard and randomness give $C'_i$ and the safeguard isn't the extracted one.
A request passes all checks under $C$ and $C'_i$ (`HolographicProtocol.checkAll`) with any strings of a proof, with or without links and under any keys, and doesn't hold (`HolographicProtocol.Holds`) for any tied weights and the extracted safeguard. -/
def Catalog.SoundOnDigests (K : Catalog)
    (E : ∀ i, MasterComparison (K.member i))
    (extractor : ∀ M : ReferenceFormat, Commitment → Trace → Option M.Secret)
    (extractor' : ∀ i,
      Commitment → Trace → Option (K.iop i).Safeguard)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  let P := K.iop
  let Rarely {Answer : _ → Type}
      (check : ∀ i, (M C' : Commitment) → Answer i → _)
      (Wrong : ∀ i, (M C' : Commitment) → _ → Answer i → Prop) :=
    RarelyFooledAfter (Answer := Σ i, Answer i)
      (Named := Commitment × (Fin (K.last + 1) → Commitment))
      (inOrder fun i => (P i).makeKeys.toRandomized) ε
      (fun (M, C') ⟨i, x⟩ => check i M (C' i) x)
      fun (M, C') Q ⟨i, x⟩ => Wrong i M (C' i) Q x
  let tied i M (check : Commitment → DeterministicAlgorithm Bool) :=
    fun ((C, π) : Commitment × EqualityProof) => do
      pure ((← (E i).check M C π) && (← check C))
  let Tied i M Q (w : (P i).Weights) :=
    ∃ matrix ∈ extractor _ M Q, (E i).Agrees (arrayOf w.1) matrix
  Rarely
    (fun i M _ (tie, x) =>
      tied i M ((P i).weights.passes false (P i).drawString · x) tie)
    (fun i M _ Q _ => ¬ ∃ w, Tied i M Q w) ∧
  Rarely
    (fun i _ => (P i).safeguard.passes true (P i).drawString)
    (fun i _ C' Q _ => extractor' i C' Q = none) ∧
  Rarely
    (fun i M _ (tie, w, ρ) =>
      tied i M (fun C => do pure ((← (P i).commit w ρ) = C)) tie)
    (fun i M _ Q (_, w, _) => ¬ Tied i M Q w) ∧
  Rarely
    (fun i _ C' (g, ρ) => do pure ((← (P i).commitSafeguard g ρ) = C'))
    (fun i _ C' Q (g, _) => extractor' i C' Q ≠ some g) ∧
  Rarely
    (fun i M C' (tie, r, π, opening) => tied i M
      (fun C => decides ((P i).checkAll C C' r π opening)) tie)
    (fun i M C' Q (_, r, π, _) => ¬ ∃ w, Tied i M Q w ∧
      ∃ g ∈ extractor' i C' Q, (P i).Holds π.1 w g r)

/-! **Reading an equality verifier description.** An equality verifier description (`SameWeightsVerifierDescription`) is _read from_ named byte strings, beside a length variant, if the implementation's parser returns its scripts and numbers, and it passes the equality program's tests of matrices and digests. The program runs these tests (`executableEqualityCheck`). -/
def SameWeightsVerifierDescription.IsReadFrom {verifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription)
    (raw : KL.Main.Sources) (i : Fin (verifierDescription.last + 1)) :
    Prop :=
  let T := (verifierDescription.contents i).schedules
  KL.Main.papers raw = .ok (E.contents.papers, true) ∧
  KL.Listed.listed (E.contents.on T false) E.contents.proofs ∧
  KL.Bond.hashed false raw T E.contents

/-! **Equality verifier descriptions that are read without a collision.** Equality verifier descriptions for the members of a catalog (`SameWeightsVerifierDescription`) are _read without a collision_ if the following holds. Their master formats have one commit-key label, and different descriptions (`MasterComparison.description`) have different written hashes (`writtenHash`).
The verifier program reads length variant $0$ of each member from some named byte strings, and its equality verifier description is read beside it (`SameWeightsVerifierDescription.IsReadFrom`). So the equality program has to run beside this length variant.
Among the strings that are hashed to validate the digests in all these length variants and joint verifier descriptions (`Catalog.IsRead`, `SameWeightsVerifierDescription.joint`), different ones have different written hashes. -/
def Catalog.EqualitiesAreRead (K : Catalog)
    (E : ∀ i, SameWeightsVerifierDescription (K.member i)) : Prop :=
  (∀ i, (E i).reference.label = (E 0).reference.label) ∧
  Set.InjOn writtenHash
    (Set.range fun i => MasterComparison.description (some (E i))) ∧
  let F i := (K.member i).variant 0
  let T i := (E i).joint.schedules
  ∃ raw raw' : Fin (K.last + 1) → KL.Main.Sources,
    (∀ i, (∃ pin spec tokens, (F i).Read pin (raw i) spec tokens) ∧
      (E i).IsReadFrom (raw' i) 0) ∧
    Set.InjOn writtenHash {x | ∃ i,
      x ∈ KL.Bridge.Tie.digested (raw i) (F i).schedules (F i).layout ∨
      x ∈ KL.Bridge.Tie.digested (raw' i) (T i) (F i).layout}

end Statements
