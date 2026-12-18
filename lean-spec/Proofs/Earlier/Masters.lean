-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Masters
import Proofs.Earlier.PickedDescriptions
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Master matrices.** A _master matrix_ is any matrix over $\mathbb{F}$ with these rows, and as many columns as the code's messages have beside the tails. -/
abbrev ReferenceFormat.Secret (M : ReferenceFormat) : Type :=
  Matrix (Fin M.rows) (Fin (M.code.len - M.tails)) Scalar

/-! **Master commitments.** The _master commitment_ to a master matrix (`ReferenceFormat`) is the commitment that the compiler makes to it (`Encoding.commit`) in the equality protocol (`SameWeightsVerifierDescription.iop`). The commit-key label is the format's, unless another is named. -/
def SameWeightsVerifierDescription.commit
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription)
    (matrix : E.reference.Secret)
    (randomness : E.format.encoding.EncodingRandomness × Salts)
    (label : Bytes := E.format.label) :
    DeterministicAlgorithm Commitment :=
  DeterministicAlgorithm.underOverride workFallback do
    let format := { E.format with label }
    format.encoding.commit true (← E.iop.drawString)
      ⟨matrix, trivial⟩ randomness

/-! **Equality proofs.** An _equality proof_ consists of a prompt, an output, proof strings (`ProofStrings`) and openings. -/
structure EqualityProof where
  (prompt output : List Token)
  strings : ProofStrings
  openings : List Bytes

/-! **The check of an equality proof.** Take a master commitment and a commitment to weights, and an equality protocol (`SameWeightsVerifierDescription.iop`). An equality proof _passes_ for them if it names the first, the compiled verifier accepts it under the second, with the empty index key (`HolographicProtocol.verify`), and the openings pass, one for each slot, the client's among them (`HolographicProtocol.readOpening`). -/
def HolographicProtocol.checkEquality (P : HolographicProtocol)
    (p : P.BatchLayout) (master own : Commitment)
    (π : EqualityProof) : DeterministicAlgorithm Bool := do
  let accepted ← P.verify own π.prompt π.output (p, {}, π.strings)
  let opened ← decides (α := Unit) do
    let (root, second, outcome, _) ←
      P.checkBatch p {} (own, master) π.strings
    let bits ← π.openings.mapM (P.readOpening p root second outcome)
    let slots := bits.map (·.1)
    guard (slots.Perm (List.range (P.maxBatchSize p)) ∧
      slotNumber π.strings.slotString ∈ slots)
  pure (π.strings.safeguardCommitment = master ∧ accepted ∧ opened)

/-! **The error of an equality proof.** The _error of an equality proof_ at $n$ hash queries by a cheating prover is
$$\frac{n}{2^{128}} + \frac{49}{2^{125}} + \frac{16 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}},$$
where $m = n + 2^{49}$. -/
def equalityError (n : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 49 : ℕ)
  n / 2 ^ 128 + 49 / 2 ^ 125 + 16 * (m + 1) * (m + 2) / 2 ^ 256 +
    1 / 2 ^ 250

/-! **Comparisons with a master.** A _comparison_ for the weights of a verifier description consists of an equality verifier description (`SameWeightsVerifierDescription`) or of nothing. In the second case, the weights' own commitment serves as the master commitment. This ties only setups that share it. -/
def MasterComparison (verifierDescription : ParsedVerifierDescription) :=
  Option (SameWeightsVerifierDescription verifierDescription)

/-! **The check of a comparison.** Its _check_ is that the equality proof passes (`HolographicProtocol.checkEquality`), or in the second case that the two commitments are equal. -/
def MasterComparison.check {verifierDescription}
    (E : MasterComparison verifierDescription)
    (master own : Commitment)
    (π : EqualityProof) : DeterministicAlgorithm Bool :=
  Option.elim E (pure (master = own))
    (·.iop.checkEquality () master own π)

/-! **The master format of a comparison.** Its master format (`ReferenceFormat`) is that of the equality verifier description, or in the second case the one that length variant $0$ lists for the weights. -/
def MasterComparison.master {verifierDescription}
    (E : MasterComparison verifierDescription) : ReferenceFormat :=
  let F := verifierDescription.contents 0
  let S := F.schedules.model
  Option.elim E ⟨S.frame, S.code, S.rows, S.tail,
    (F.layout.laid.headD []).filter (·.n.kind = .weight)⟩
    (·.reference)

/-! **Full comparisons.** It is _full_ unless it has an equality verifier description that _names no model_, which means that its commit-key label for the master matrix begins with `root: rows alone`. -/
def MasterComparison.Full {verifierDescription}
    (E : MasterComparison verifierDescription) : Prop :=
  Option.all (fun E => !decide
    ("root: rows alone".toUTF8.toList <+:
      E.contents.papers.guard.frame)) E

/-! **Weights that agree with a master matrix.** Under a comparison (`MasterComparison`), weights, as an array (`arrayOf`), _agree_ with a master matrix if the following holds.

Without an equality verifier description, they are the matrix.
With an equality verifier description, the two have the same tensors (`tensorsOf`). If the comparison isn't full (`MasterComparison.Full`), this is asked only of the tensors that the master format lists. -/
def MasterComparison.Agrees {verifierDescription}
    (E : MasterComparison verifierDescription)
    (weights : List ℕ → Scalar) (matrix : E.master.Secret) : Prop :=
  let F := verifierDescription.contents 0
  if Option.isNone E then weights = arrayOf matrix
  else
    ∀ layer name, (E.Full ∨ ∃ t ∈ E.master.layout,
        t.n.layer = layer ∧ t.n.key = name) →
      tensorsOf (F.layout.laid.headD []) weights layer name =
        tensorsOf E.master.layout (arrayOf matrix) layer name

/-! **The description of a comparison.** The _description_ of a comparison (`MasterComparison`) is a byte string. Without an equality verifier description, it is the written form of length variant $0$ (`writtenForm`). Otherwise programs of the implementation compute it from both. A theorem says what it fixes (`Proved.labelFixesMaster`). -/
def MasterComparison.description {verifierDescription}
    (E : MasterComparison verifierDescription) : Bytes :=
  let F := verifierDescription.contents 0
  Option.elim E (writtenForm F false)
    (·.contents.bytes F.schedules F.layout)

/-! **Soundness under a master commitment.** Let a catalog be given (`Catalog`), with a comparison for the weights of each member (`MasterComparison`). For each master format, let an extractor map a commitment and a query log to a master matrix or to nothing. Let $\mathcal E_i$ be the extractor for the comparison of member $i$. The catalog is _sound under a master commitment with_ these extractors and error $\varepsilon$ if the following holds.
An adversary has three stages, which pass on a state and make at most $n_1$, $n_2$ and $n_3$ hash queries. The first returns a master commitment $M$. The second returns, for each member $i$, a commitment $C_i$ and an equality proof. The third is adaptive (`AdaptiveAdversary`) and sends at most $k$ submissions (`Submission`), each with a member and a proof for this member.
The stages run in order, the first with query log $Q$. For each $i$, the comparison's check (`MasterComparison.check`) is run on $M$, $C_i$ and the equality proof. The reply to a proof for member $i$ is its accepted prompts under $C_i$ (`HolographicProtocol.acceptedPrompts`).
For each member $i$, with probability at most $\varepsilon(n_1 + n_2 + n_3, k)$, its check passes and the following holds. Some submission for $i$ has an accepted prompt, and no single choice of weights that agree with $\mathcal E_i(M, Q)$ (`MasterComparison.Agrees`) makes the output of every submission for $i$ valid with each of its accepted prompts. -/
def SoundUnderMaster {K : Catalog}
    (E : ∀ i, MasterComparison (K.member i))
    (extractor : ∀ M : ReferenceFormat, Commitment → Trace → Option M.Secret)
    (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n₁ n₂ n₃ k : ℕ) (State : Type)
    (first : RandomizedAlgorithm (Commitment × State))
    (second : State → RandomizedAlgorithm
      ((Fin (K.last + 1) → Commitment × EqualityProof) × State))
    (third : State → AdaptiveAdversary
      (Submission × Σ i, (K.iop i).Proof) (List (List Token))),
    first.QueryBound n₁ → (∀ state, (second state).QueryBound n₂) →
    (∀ state, (third state).Bound n₃ k) →
    ∀ i, Prob (do
        let ((M, state), Q) ← first.withTrace
        let (own, state) ← second state
        let passed ← DeterministicAlgorithm.toRandomized <|
          (List.finRange _).filterM fun i =>
            (E i).check M (own i).1 (own i).2
        let run ← (third state).run fun (r, ⟨i, proof⟩) =>
          (K.iop i).acceptedPrompts (own i).1 r proof
        pure (M, Q, passed, run))
      {(M, Q, passed, run) | (i ∈ passed) ∧
        ∀ weights : Option (K.iop i).Weights, ∃ r proof prompts,
        ((r, ⟨i, proof⟩), prompts) ∈ run ∧ ∃ x ∈ prompts,
          ¬ ∃ matrix ∈ extractor _ M Q, ∃ w ∈ weights,
            (E i).Agrees (arrayOf w.1) matrix ∧
            (K.iop i).ValidOutput w x r.output}
      ≤ ε (n₁ + n₂ + n₃) k

/-! **Soundness on requests under a master commitment.** Let a catalog be given, with comparisons and extractors $\mathcal E_i$ as before (`SoundUnderMaster`), and an extractor $\mathcal E'_i$ for the safeguards of each member $i$. The catalog is _sound on requests under a master commitment with_ these extractors and error $\varepsilon$ if the following holds.
An adversary has three stages as before. The first also returns a commitment $C'_i$ for each member $i$. The third also sends a request by slot (`SlotRequest`) with each proof.
The reply to a proof for member $i$ is the results of its two checks under $C_i$ and $C'_i$ (`HolographicProtocol.bothChecks`).
For each member $i$, with probability at most $\varepsilon(n_1 + n_2 + n_3, k)$, its check passes and the following holds. Some proof for $i$ has an accepted prompt and bits that pass at its client's slot, and no single choice of weights that agree with $\mathcal E_i(M, Q)$ (`MasterComparison.Agrees`) makes, in all such cases, the output valid and the bits those of the weights and the safeguard $\mathcal E'_i(C'_i, Q)$. -/
def SoundOnRequestsUnderMaster {K : Catalog}
    (E : ∀ i, MasterComparison (K.member i))
    (extractor : ∀ M : ReferenceFormat, Commitment → Trace → Option M.Secret)
    (extractor' : ∀ i,
      Commitment → Trace → Option (K.iop i).Safeguard)
    (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n₁ n₂ n₃ k : ℕ) (State : Type)
    (first : RandomizedAlgorithm
      ((Commitment × (Fin (K.last + 1) → Commitment)) × State))
    (second : State → RandomizedAlgorithm
      ((Fin (K.last + 1) → Commitment × EqualityProof) × State))
    (third : State → AdaptiveAdversary
      (Submission × (Σ i, (K.iop i).Proof) × SlotRequest)
      (List (List Token) × Bool)),
    first.QueryBound n₁ → (∀ state, (second state).QueryBound n₂) →
    (∀ state, (third state).Bound n₃ k) →
    ∀ i, Prob (do
        let (((M, C'), state), Q) ← first.withTrace
        let (own, state) ← second state
        let passed ← DeterministicAlgorithm.toRandomized <|
          (List.finRange _).filterM fun i =>
            (E i).check M (own i).1 (own i).2
        let run ← (third state).run fun (r, ⟨i, proof⟩, b) =>
          (K.iop i).bothChecks (own i).1 (C' i) r proof b
        pure (M, C', Q, passed, run))
      {(M, C', Q, passed, run) | (i ∈ passed) ∧
        ∀ weights : Option (K.iop i).Weights,
        ∃ r proof b prompts,
          ((r, ⟨i, proof⟩, b), prompts, true) ∈ run ∧
          b.slot = slotNumber proof.2.2.slotString ∧ ∃ x ∈ prompts,
            ¬ ∃ matrix ∈ extractor _ M Q, ∃ w ∈ weights,
              ∃ g ∈ extractor' i (C' i) Q,
              (E i).Agrees (arrayOf w.1) matrix ∧
              (K.iop i).ValidOutput w x r.output ∧
              b.bits = (K.iop i).bits proof.1 w g x r.output}
      ≤ ε (n₁ + n₂ + n₃) k

/-! **Soundness by name under a master commitment.** Let a verifier description be given, with a comparison (`MasterComparison`), an extractor $\mathcal E$ for its master format and an extractor $\mathcal E'$ for safeguards. For weights or nothing and a safeguard or nothing, take the game by name with these in place of extracted ones (`ParsedVerifierDescription.gameByName`). The verifier description is _sound by name under a master commitment with_ these extractors and error $\varepsilon$ if the following holds.
An adversary has three stages as before (`SoundUnderMaster`). The first returns a master commitment $M$ and a commitment $C'$, and the second a commitment $C$ and an equality proof. The third sends at most $k$ messages of the game.
The first stage has the query log $Q$. The comparison's check is run on $M$, $C$ and the equality proof, and the game replies under $C$ and $C'$.
With probability at most $\varepsilon(n_1 + n_2 + n_3, k)$, the check passes and the adversary wins the game with the safeguard $\mathcal E'(C', Q)$, both with no weights and with all weights that agree with $\mathcal E(M, Q)$ (`MasterComparison.Agrees`). -/
def SoundByNameUnderMaster {V : ParsedVerifierDescription}
    (E : MasterComparison V)
    (extractor : Commitment → Trace → Option E.master.Secret)
    (extractor' : Commitment → Trace → Option V.iop.Safeguard)
    (ε : (queries messages : ℕ) → ℝ≥0∞) : Prop :=
  let G weights safeguard :=
    V.gameByName (fun _ _ => weights) fun _ _ => safeguard
  let Message := V.iop.Proof × Bytes × (Submission ⊕ SlotRequest)
  let Reply := List (List Token) ⊕ Bool
  ∀ (n₁ n₂ n₃ k : ℕ) (State : Type)
    (first : RandomizedAlgorithm ((Commitment × Commitment) × State))
    (second : State →
      RandomizedAlgorithm ((Commitment × EqualityProof) × State))
    (third : State → AdaptiveAdversary Message Reply),
    first.QueryBound n₁ → (∀ state, (second state).QueryBound n₂) →
    (∀ state, (third state).Bound n₃ k) →
    Prob (do
        let (((M, C'), state), Q) ← first.withTrace
        let ((C, π), state) ← second state
        let passes ← (E.check M C π).toRandomized
        let run : List (Message × Reply) ←
          (third state).run ((G none none).replyTo (C, C'))
        pure (passes ∧ ∀ weights : Option V.iop.Weights,
          (∀ w ∈ weights, ∃ matrix ∈ extractor M Q,
            E.Agrees (arrayOf w.1) matrix) →
          (G weights (extractor' C' Q)).Wins (C, C') Q run))
      {won | won} ≤ ε (n₁ + n₂ + n₃) k

/-! **The game under a master commitment, in turns.** Let a catalog be given, with comparisons and extractors $\mathcal E_i$ and $\mathcal E'_i$ as before (`SoundOnRequestsUnderMaster`). In the _game in turns_ (`Game`) there are a master commitment $M$ and, for each member $i$, a commitment $C'_i$.
A message names a member $i$ and any commitment $C$. It has an equality proof, or a submission (`Submission`) with a proof for this member and possibly a request by slot (`SlotRequest`).
The reply to an equality proof says whether the comparison's check passes on $M$ and $C$ (`MasterComparison.check`). The reply to a proof alone is its accepted prompts under $C$ (`HolographicProtocol.acceptedPrompts`). With a request by slot, it is the results of the two checks under $C$ and $C'_i$ (`HolographicProtocol.bothChecks`).
Let $Q$ be the query log. The adversary wins if, for every choice of weights for each member and commitment, the following holds for some $i$ and $C$ with an equality proof that passes and a proof with an accepted prompt $x$. Call the chosen weights _tied_ if they agree with $\mathcal E_i(M, Q)$ (`MasterComparison.Agrees`).
The proof is alone, and the output isn't valid with $x$ for tied weights. Or bits pass at the client's slot, and there are no tied weights for which the output is valid and which have these bits with $\mathcal E'_i(C'_i, Q)$. So texts that are accepted beside bits that fail count only if their proof is also sent alone. -/
def Catalog.masterGame (K : Catalog)
    (E : ∀ i, MasterComparison (K.member i))
    (extractor : ∀ M : ReferenceFormat, Commitment → Trace → Option M.Secret)
    (extractor' : ∀ i,
      Commitment → Trace → Option (K.iop i).Safeguard) :
    Game where
  Commitments := Commitment × (Fin (K.last + 1) → Commitment)
  Message := Σ i, Commitment × (EqualityProof ⊕
    Submission × (K.iop i).Proof × Option SlotRequest)
  Reply := Bool ⊕ List (List Token) × Bool
  replyTo := fun (M, C') => fun
    | ⟨i, C, .inl π⟩ => .inl <$> (E i).check M C π
    | ⟨i, C, .inr (r, proof, none)⟩ => do
      pure (.inr (← (K.iop i).acceptedPrompts C r proof, false))
    | ⟨i, C, .inr (r, proof, some b)⟩ =>
      .inr <$> (K.iop i).bothChecks C (C' i) r proof b
  Wins := fun (M, C') Q run =>
    ∀ weights : ∀ i, Commitment → Option (K.iop i).Weights,
    ∃ i C π r proof bySlot prompts, ∃ passes : Bool,
      (⟨i, C, .inl π⟩, .inl true) ∈ run ∧
      (⟨i, C, .inr (r, proof, bySlot)⟩, .inr (prompts, passes)) ∈ run ∧
      ∃ x ∈ prompts,
        let Tied w := w ∈ weights i C ∧ ∃ matrix ∈ extractor _ M Q,
          (E i).Agrees (arrayOf w.1) matrix
        (bySlot = none ∧
          ¬ ∃ w, Tied w ∧ (K.iop i).ValidOutput w x r.output) ∨
        ∃ b ∈ bySlot, passes ∧ b.slot = slotNumber proof.2.2.slotString ∧
          ¬ ∃ w, Tied w ∧ ∃ g ∈ extractor' i (C' i) Q,
            (K.iop i).ValidOutput w x r.output ∧
            b.bits = (K.iop i).bits proof.1 w g x r.output

end Statements
