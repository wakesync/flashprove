-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Sites
import Proofs.Earlier.LongExactRequests
import Proofs.Earlier.Together
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Co-committed services: services that may share commitments.** A _co-committed service_ consists of a verifier description (`ParsedVerifierDescription`), a prover description that may have partial length variants (`PartialProverDescription`), and a proof bound that the prover description of length variant $0$ allows (`AllowsLinks`). It also has a batch layout for each request on its own, which its service doesn't use. -/
structure CoService where
  verifierDescription : ParsedVerifierDescription
  proverDescription : PartialProverDescription verifierDescription
  bound : ChosenProofBound
  renews : AllowsLinks (verifierDescription.contents 0).schedules
    (proverDescription.contents 0) bound.links bound.batches
  alone : List Token × List Token → verifierDescription.iop.BatchLayout

/-! **The form of a commitment.** In a length variant of a verifier description, the _form_ of the commitment to a secret consists of the numbers that the length variant lists for the word's code, rows and tails, and of the commit-key label (`CommitmentFormat`). For the safeguard it also has what the length variant lists for the spare rows and the random string. -/
def commitmentForm (T : KL.Klv.Papers) (ofSafeguard : Bool) :=
  let S := halfOf T ofSafeguard
  ((S.code, S.rows, S.tail, S.frame),
    bif ofSafeguard
      then some (T.index.labels, T.index.carried, T.index.spare)
      else none)

/-! **The forms of a co-committed service.** The forms of a co-committed service are those of its length variant $0$. -/
def CoService.form (S : CoService) :=
  commitmentForm (S.verifierDescription.contents 0).schedules

/-! **Co-committed services.** _Co-committed services_ consist of the following.

There is a number of co-committed services (`CoService`).
There are one or more _choices of tables_. Each gives tables to every co-committed service (`Tables`).
There is a number of commitments. Each co-committed service names one for its weights and one for its safeguard, and each commitment is named. Where it is named twice, it is for the same one of the two secrets, with the same form (`commitmentForm`). -/
structure CoServices where
  count : ℕ
  member : Fin count → CoService
  last : ℕ
  tables : Fin (last + 1) → ∀ i, Tables (member i).verifierDescription
  commitments : ℕ
  commitmentOf : Fin count → (ofSafeguard : Bool) → Fin commitments
  named : ∀ k, ∃ i g, commitmentOf i g = k
  alike : ∀ i g j g', commitmentOf i g = commitmentOf j g' →
    g = g' ∧ (member i).form g = (member j).form g

/-! **The protocols of co-committed services.** Each of the co-committed services (`CoServices`) has the protocol of its verifier description (`ParsedVerifierDescription.iop`). -/
abbrev CoServices.iop (J : CoServices) (i : Fin J.count) : HolographicProtocol :=
  (J.member i).verifierDescription.iop

/-! **The secrets of co-committed services.** The _secrets_ of co-committed services (`CoServices`) are weights, a safeguard and lists of scores (`HonestProvers.score`) for each co-committed service. Under each choice of tables, co-committed services that share a commitment have the same committed matrix for it (`Tables.matrix`), and the tables of each co-committed service are witnesses for its secrets and the batches that fit (`Tables.AreWitnesses`). -/
structure CoServices.Secrets (J : CoServices) where
  own : ∀ i, (J.iop i).Secrets
  scoresToTry : Fin J.count → ClientRequest → List ℕ
  tied : ∀ c i j g, J.commitmentOf i g = J.commitmentOf j g →
    (J.tables c i).matrix (own i) g = (J.tables c j).matrix (own j) g
  areWitnesses : ∀ c i, (J.tables c i).AreWitnesses
    (J.member i).proverDescription.contents (own i)
    ((J.member i).proverDescription.Fits (own i))

/-! **The honest provers of co-committed services.** With these lists and a choice of tables, each co-committed service has honest provers (`Tables.provers`). -/
abbrev CoServices.provers (J : CoServices) (secrets : J.Secrets)
    (c : Fin (J.last + 1)) (i : Fin J.count) :
    HonestProvers (J.iop i) :=
  (J.tables c i).provers (J.member i).proverDescription.contents
    (J.member i).alone
    (secrets.scoresToTry i)

/-! **The commit programs of a co-committed service.** The _commit programs_ of a co-committed service (`CoService`) are those of its length variant $0$ (`oneTimeProgramOf`), with its conditions on secrets (`ConstrainedModel`). -/
def CoService.offline (S : CoService) (ofSafeguard : Bool) : ProverProgram :=
  oneTimeProgramOf (S.verifierDescription.variant 0)
    (S.proverDescription.contents 0) ofSafeguard false
    (S.verifierDescription.IsWeights, S.verifierDescription.IsSafeguard)

/-! **The shared randomness of co-committed services.** Co-committed services draw this for each commitment, with as many cells as the longest line of their commit programs. -/
def CoServices.draw (J : CoServices) :
    RandomizedAlgorithm (Fin J.commitments → RandomTape × Salts) :=
  inOrder fun _ => drawShared <| Finset.univ.sup fun i =>
    max ((J.member i).offline false).cells ((J.member i).offline true).cells

/-! **The start of a co-committed service.** A co-committed service _starts_ (`HonestProvers.startWith`) by taking over the randomness of its two commitments. -/
def CoServices.start (J : CoServices) (secrets : J.Secrets) (c : Fin (J.last + 1))
    (shared : Fin J.commitments → RandomTape × Salts)
    (i : Fin J.count) :=
  (J.provers secrets c i).startWith (secrets.own i) <|
    withShared (J.member i).offline (J.member i).verifierDescription.format
      (shared ∘ J.commitmentOf i)

/-! **The service of one co-committed service.** After that it acts as its honest service with renewals (`HonestProvers.renewingService`), so it has copies of its own. -/
abbrev CoServices.each (J : CoServices) (secrets : J.Secrets)
    (c : Fin (J.last + 1)) (i : Fin J.count) :=
  (J.provers secrets c i).renewingService (J.member i).bound
    (secrets.own i)

/-! **The service of co-committed services.** The _service_ of co-committed services with their secrets (`CoServices.Secrets`) draws one of the choices of tables, with a key schedule or none (`Service.drawn`). It draws the shared randomness, starts all co-committed services in order, and runs them together (`Service.together`). -/
def CoServices.service (J : CoServices) (secrets : J.Secrets)
    (keys : Option (KeySchedule (jointInterface J.iop).Mode)) :
    Service (jointInterface J.iop) :=
  Service.drawn keys fun c => Service.together (J.each secrets c) do
    inOrder (J.start secrets c (← J.draw))

/-! **The limits of co-committed services.** The _limits_ of co-committed services with their secrets are the joint limits (`jointLimits`) for the batches that fit (`PartialProverDescription`) with their scores (`HonestProvers.scored`), and a given number of turns. With partial length variants they depend on the secrets, and the leak doesn't count what the batch layout reveals. -/
def CoServices.limits (J : CoServices) (secrets : J.Secrets) :=
  jointLimits (P := J.iop) fun i p requests =>
    (J.member i).proverDescription.Fits (secrets.own i) p
      ((J.provers secrets 0 i).scored (secrets.own i).1 requests)

/-! **The leak of co-committed services.** The _leak_ of a turn consists of the scores, positions and bits at its co-committed service (`HonestProvers.renewingLeak`). -/
def CoServices.leak (J : CoServices) (secrets : J.Secrets)
    (turn : Batch (jointInterface J.iop).Mode) :=
  (J.provers secrets 0 turn.mode.1).renewingLeak (secrets.own _)
    ⟨turn.mode.2, turn.members⟩

/-! **Serving at all co-committed services.** Under a hash function, co-committed services with their secrets (`CoServices.Secrets`) _serve_ in a view with bits if

- each co-committed service serves every turn (`HonestProvers.ServesEveryTurn`) in its part of the view (`ServiceView.part`), and
- co-committed services that share a commitment publish the same value for it. -/
def CoServices.Serves (J : CoServices) (secrets : J.Secrets) (hash : Hash)
    (view : ServiceView (jointInterface J.iop).withBits) : Prop :=
  (∀ i, (J.provers secrets 0 i).ServesEveryTurn (J.member i).bound
    (secrets.own i) hash (view.part i)) ∧
  ∃ C : Fin J.commitments → Commitment, ∀ i,
    (view.published i).1 = C (J.commitmentOf i false) ∧
    (view.published i).2.safeguardCommitment = C (J.commitmentOf i true)

/-! **The number of copies.** A co-committed service whose proof bound allows $r$ renewals makes up to $r + 1$ copies of each secret. The _number of copies_ is the sum of $r + 1$ over all co-committed services. -/
def CoServices.copies (J : CoServices) : ℕ :=
  ∑ i, ((J.member i).bound.links + 1)

/-! **The error of co-committed services.** For $m$ co-committed services with $N$ copies, within $t$ turns, the _error of co-committed services_ is $(9 (N + 1) t + (m + 1) N^2) / 2^{160}$. -/
def coServicesError (m N t : ℕ) : ℝ≥0∞ :=
  (9 * (N + 1) * t + (m + 1) * N ^ 2) / 2 ^ 160

/-! **Shared words that suffice.** For each $i$ in a finite set, let there be a length variant of a verifier description, a prover description, a proof bound of $r_i$ renewals, and a numbered commitment for each secret. The _words suffice_ if $\sum_i (r_i + 1) \le 2^{16}$, each proof bound allows at most $2^{15}$ batches on a copy, and the following holds for each $i$ and each secret.
By the prover program (`listedOneTimeProgram`), the first attempt of the commit proof shows no answer for the word but array $2$, the answer under the envelope.
Let the first attempts of the commit proof and of a link of $j$ open $a_j$ and $b_j$ symbols of the word (`symbolsOpened`). Then $2 + \sum_j (a_j + r_j b_j)$ is at most the word's number of tails, or $s + 2$ if answers skip $s > 0$ columns (`CommitmentFormat`), where $j$ runs over all that have the same commitment as $i$. -/
def WordsSuffice {ι : Type} [Fintype ι] {n : ℕ} (T : ι → KL.Klv.Papers)
    (proverDescription : ι → KL.Klv.Scrolls) (bound : ι → ChosenProofBound)
    (commitmentOf : ι → Bool → Fin n) : Prop :=
  let program i := listedOneTimeProgram (T i) (proverDescription i)
  ∑ i, ((bound i).links + 1) ≤ 2 ^ 16 ∧
  ∀ i, (bound i).batches ≤ 2 ^ 15 ∧ ∀ g,
    (∀ a ∈ (program i g false).data.1.view.answers, a.2.1 = 1 → a.1 = 2) ∧
    let opens j := symbolsOpened (program j g false).moves.1 1 +
      (bound j).links * symbolsOpened (program j g true).moves.1 1
    let S := halfOf (T i) g
    (∑ j with commitmentOf j g = commitmentOf i g, opens j) + 2 ≤
      if S.code.skip = 0 then S.tail else S.code.skip + 2

/-! **Co-committed services that fit.** Co-committed services (`CoServices`) _fit_ if their words suffice, with the verifier description and prover description of length variant $0$ of each. -/
def CoServices.Fit (J : CoServices) : Prop :=
  WordsSuffice
    (fun i => ((J.member i).verifierDescription.contents 0).schedules)
    (fun i => (J.member i).proverDescription.contents 0)
    (fun i => (J.member i).bound) J.commitmentOf

/-! **Quiet secrets.** Secrets of co-committed services (`CoServices.Secrets`) are _quiet_ if the following holds at each co-committed service that has a partial length variant, and hence the bf16 transformer for long texts (`longBf16Transformer`). In each layer, the weights' tensors (`tensorsOf`) named `heard`, `q` and `k` are $0$. -/
def CoServices.Secrets.Quiet {J : CoServices} (secrets : J.Secrets) : Prop :=
  ∀ i variant, (J.member i).proverDescription.isPartial variant →
    let L := ((J.member i).verifierDescription.contents 0).layout
    let W := tensorsOf (L.laid.headD []) (arrayOf (secrets.own i).1.1)
    ∀ Z a b c d, L.lineup = .far Z a b c d → ∀ layer < Z.layers,
      ∀ name ∈ ["heard", "q", "k"], W layer name = 0

end Statements
